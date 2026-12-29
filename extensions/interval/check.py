#!/usr/bin/env python3
"""Build the interval proof after the main Lean check. Use lake env python3 -B."""

import os
import re
import sys
from argparse import ArgumentParser
from pathlib import Path
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / "checks"))
from theorem1 import Build, certificates, tables  # noqa: E402

SPACE = "Theory.KitaevCut.Wide"
SOURCE = ROOT / "Kitaev" / "Cut"


def read(name):
    return certificates.read(name, HERE)


def replace(src, old, new, count=1):
    if src.count(old) != count:
        raise ValueError(f"expected {count} occurrences of {old!r}")
    return src.replace(old, new)


def source(name):
    src = (SOURCE / f"{name}.lean").read_text()
    for key in ["namespace", "end"]:
        src = replace(src, f"{key} Theory.KitaevCut", f"{key} {SPACE}")
    src = src.replace("import Kitaev.Cut.Held", "import WideHeld")
    src = src.replace("if_neg", "ite_eq_right").replace("if_pos", "ite_eq_left")
    # Use the full long-chain margin at every length, including the short end test.
    count = {"Held": 2, "Final": 2, "Range": 1}.get(name, 0)
    return replace(src, "1/1000", "1827/409600", count)


def constants(src, values):
    for key, value in values.items():
        src, count = re.subn(f"^def {key} : ℚ := .+$", f"def {key} : ℚ := {value}", src, flags=re.M)
        if count != 1:
            raise ValueError(f"missing constant {key}")
    return src


def write_module(build, name, src):
    (build.out / f"{name}.lean").write_text(src)
    build.module(name)


def library(build):
    """Specialize the original proofs in a separate namespace, leaving the submission intact."""
    n, w = read("N064"), read("W064")
    if n["c1"] != n["c2"]:
        raise ValueError("unequal noise ends")
    noise = {"nuq": n["nu"], "dnu": n["dnu"], "c12": n["c1"], "CQ": n["C"]}
    held = constants(source("Held"), {k: f"{v}/17592186044416" for k, v in noise.items()})
    write_module(build, "WideHeld", held)

    # G multiplies the signed table value. A lower approximation suffices on negative cells.
    src = source("BaseTab")
    src = replace(src, "65536) 1099511627776 (fa:ℤ)", "65536) 1262406807358 (fa:ℤ)", 4)
    src = replace(src, "(hG : 1 ≤ G)", "(hG : 1262406807358/2^40 ≤ G)")
    src = replace(src, "have G1 : 1 ≤ G := by rw [hG, add_assoc]; exact le_add_of_nonneg_right (by positivity)",
                  """have G1 : 1262406807358/2^40 ≤ G := by
      rw [hG, Real.sq_sqrt mu0]
      simp only [P, CQ]
      norm_num""")
    write_module(build, "WideBase", src)
    write_module(build, "WideTab", "import WideBase\nimport Kitaev.Cut.Tab\n")

    # The first tail level is now 12. Reuse the small-chain lemma and the original tree induction.
    src = source("Top")
    body = src[src.index("section\nvariable {s B M"):]
    top = "import Kitaev.Cut.Top\n\n" + src[src.index("set_option"):src.index("namespace Form")]
    body, count = re.subn(r"\b8\b", "12", body)
    if count != 53:
        raise ValueError("unexpected tail induction indices")
    write_module(build, "WideTop", top + body)

    src = source("Final")
    src = replace(src, "import Kitaev.Cut.BaseTab", "import WideBase")
    src = replace(src, "import Kitaev.Cut.Top", "import WideTop")
    src = replace(src, "eight levels", "twelve levels")
    src = replace(src, "31/500", "8/125")
    src = replace(src, "3600", "1240", 2)
    # Choose a narrower tail at the finer scale and charge at most 4/800 overall.
    src = replace(src, " 8 ", " 12 ", 6)
    src = replace(src, "2^8", "2^12", 4)
    src = replace(src, "1/260", "1/1040", 5)
    src = replace(src, "1/172000", "1/2600000", 2)
    src = replace(src, "(a := 1/200)", "(a := 1/800)")
    write_module(build, "WideFinal", src)

    # The upper certificate fixes a common profile for the two endpoints.
    twice = 2*w["c"] + 798*w["d0"] + 601*w["d"][0] + 201*w["d"][1]
    src = replace(source("Range"), ".num", ".wideNum", 28)
    src = replace(src, "31/500", "8/125", 2)
    src = constants(src, {"E₀": f"{w['E']}/17592186044416", "d₀": f"{w['d0']}/17592186044416",
                          "w₀": f"{twice}/35184372088832"})
    write_module(build, "WideRange", src)


def table_files(writer):
    data = read("tables")
    if len(data["levels"]) != 12:
        raise ValueError("expected twelve steps")
    kind = tables.Kind(data, "Wide", SPACE + ".Tables", "Pack " + SPACE + ".BaseTab",
                       "WideTab", "WideFinal", "N0, N1, Nγ, nuq, dnu, cQ, c12, CQ", "w₀, d₀")
    tables.entries(writer, kind)
    names = tables.tests(writer, kind)
    body = f"""{tables.joined(kind)}
theorem lower {{e : ℝ}} (he : 0 < e) (h1 : e ≤ 8/125) (HW : HeldW e E₀ w₁ w₂ d₀)
    (HN : HeldN e he) (n : ℕ) (v : Cube n → ℝ) :
    1827/409600 * (v ⬝ᵥ v) ≤ KitaevCut.q (D e n) v := by
  refine chain_lower he h1 HW HN (V0 := VC0) (V8 := VC12) (m := {data["closed"]})
    (fun s B M hs hs' hB hM k => ?_) (fun s B M hs hM h => ?_)
    (by norm_num) (by norm_num) (ev2 closed_ok) n v
{tables.scales(kind)}"""
    writer.write("WideTables", ["WideRange", kind.final, *names], body, kind.space,
                 kind.also + " Window Cert")


def configure(out, jobs, resume):
    build = Build(jobs, resume)
    build.out, build.obj = out, out / "out"
    build.obj.mkdir(parents=True, exist_ok=True)
    build.env["LEAN_PATH"] = str(build.obj) + os.pathsep + build.env["LEAN_PATH"]
    return build


def add_tables(build):
    library(build)
    writer = certificates.Writer(build.out)
    table_files(writer)
    for module in writer.names:
        build.module(module)


def add_nodes(build):
    writer = certificates.Writer(build.out)
    # The original generators take their inputs from the submission directory.
    old_read = certificates.read
    with patch.object(certificates, "read", lambda key: old_read(key, HERE)):
        certificates.cut(writer, "W064")
        certificates.noise(writer, "N064")
    for module in writer.names:
        build.module(module)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--out", type=Path, default=ROOT / ".lake" / "interval")
    parser.add_argument("--resume", action="store_true")
    parser.add_argument("--upper-only", action="store_true",
                        help="skip the final combination with the spin proof")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("at least one job is required")
    base = ROOT / ".lake" / "theorem1" / "out"
    required = ["Zero", "ProofAudit", "W062Good", "N062Good", "FiniteReturn"]
    if not args.upper_only:
        required.append("RootLimit")
    previous = [base / f"{name}.olean" for name in required]
    for obj in previous:
        if not obj.exists():
            raise SystemExit(f"Missing {obj}. Run checks/theorem1.py first.")
    build = configure(args.out.resolve(), args.jobs, args.resume)
    add_nodes(build)
    add_tables(build)
    build.copy(HERE / "RootDistance.lean")
    build.copy(HERE / "WideNodes.lean")
    build.jobs["WideNodes"].inputs.extend(previous[2:4])
    build.copy(HERE / "Interval.lean", again=True)
    build.copy(HERE / "WindowTest.lean", again=True)
    if not args.upper_only:
        build.copy(HERE / "Bracket.lean", again=True)
    build.run()
    (build.out / "modules.txt").write_text("".join(name + "\n" for name in build.jobs))


if __name__ == "__main__":
    main()
