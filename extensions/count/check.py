#!/usr/bin/env python3
"""Build the count proof after the main Lean check. Use lake env python3 -B."""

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
sys.path.insert(0, str(ROOT))
from extensions.count import generate, settings, reach  # noqa: E402

SOURCE = ROOT / "Kitaev" / "Cut"


def read(name):
    return certificates.read(name, HERE)


def replace(src, old, new, count=1):
    if src.count(old) != count:
        raise ValueError(f"expected {count} occurrences of {old!r}")
    return src.replace(old, new)


def source(name, cfg):
    src = (SOURCE / f"{name}.lean").read_text()
    for key in ["namespace", "end"]:
        src = replace(src, f"{key} Theory.KitaevCut", f"{key} {cfg.SPACE}")
    src = src.replace("import Kitaev.Cut.Held", f"import {cfg.NAME}Held")
    src = src.replace("if_neg", "ite_eq_right").replace("if_pos", "ite_eq_left")
    # Use the full long-chain margin at every length, including the short end test.
    count = {"Held": 2, "Final": 2, "Range": 1}.get(name, 0)
    return replace(src, "1/1000", str(cfg.TARGET), count)


def constants(src, values):
    for key, value in values.items():
        src, count = re.subn(f"^def {key} : ℚ := .+$", f"def {key} : ℚ := {value}", src, flags=re.M)
        if count != 1:
            raise ValueError(f"missing constant {key}")
    return src


def write_module(build, name, src):
    (build.out / f"{name}.lean").write_text(src)
    build.module(name)


def common(build):
    """Specialize the original proofs in a separate namespace, leaving the submission intact."""
    build.copy(HERE / "CountGrid.lean")
    build.copy(HERE / "CountRows.lean")
    write_module(build, "CountCore", generate.base())


def library(build, cfg):
    name = cfg.NAME
    n = read("N066")
    if n["c1"] != n["c2"]:
        raise ValueError("unequal noise ends")
    noise = {"nuq": n["nu"], "dnu": n["dnu"], "c12": n["c1"], "CQ": n["C"]}
    values = {k: f"{v}/17592186044416" for k, v in noise.items()}
    if cfg is reach:
        values.update(zip(["nuq", "dnu", "c12"], cfg.NOISE))
    held = constants(source("Held", cfg), values)
    write_module(build, name+"Held", held)

    write_module(build, name+"Pairs", generate.pairs(cfg))

    # Attach the closed tail to the last computed level.
    last = str(cfg.LEVELS)
    minimum = read(cfg.TABLE)["closed"]
    src = source("Top", cfg)
    body = src[src.index("section\nvariable {s B M"):]
    top = "import Kitaev.Cut.Top\n\n" + src[src.index("set_option"):src.index("namespace Form")]
    body, count = re.subn(r"\b8\b", last, body)
    if count != 53:
        raise ValueError("unexpected tail induction indices")
    write_module(build, name+"Top", top + body)

    src = source("Final", cfg)
    src = replace(src, "import Kitaev.Cut.BaseTab", f"import {name}Pairs")
    src = replace(src, "import Kitaev.Cut.Top", f"import {name}Top")
    src = replace(src, "open Window Pack BaseTab", "open Window Pack")
    src = replace(src, "eight levels", last + " levels")
    src = replace(src, "31/500", str(cfg.TOP))
    src = replace(src, "3600", str(minimum), 2)
    src = replace(src, " 8 ", f" {last} ", 6)
    src = replace(src, "2^8", f"2^{last}", 4)
    src = replace(src, "1/260", str(cfg.WIDTH), 5)
    src = replace(src, "1/172000", str(cfg.KAPPA), 2)
    src = replace(src, "(a := 1/200)", f"(a := {cfg.TAIL/4})")
    write_module(build, name+"Final", src)

    # Optimize one common profile. The rational inequalities are proved by PairW.
    src = replace(source("Range", cfg), ".num", f".{name.lower()}Num", 28)
    src = replace(src, "def w₀ : ℚ := 3804338459275/35184372088832\n", "")
    src = replace(src, "those of the certificate at `31/500`", "a common bound for the pair")
    src = constants(src, dict(zip(["E₀", "d₀", "w₁", "w₂"], cfg.PROFILE)))
    write_module(build, name+"Range", src)
    write_module(build, name+"Settings", generate.spec(cfg))


def table_files(writer, cfg):
    prefix = cfg.NAME
    data = read(cfg.TABLE)
    if len(data["levels"]) != cfg.LEVELS:
        raise ValueError("wrong number of steps")
    kind = tables.Kind(data, prefix, cfg.SPACE + ".Tables", "Pack", "Kitaev.Cut.Tab",
                       prefix+"Final", "N0, N1, Nγ, nuq, dnu, cQ, c12, CQ", "d₀")
    tables.entries(writer, kind)

    # The doubling tests and the ends are unchanged. Replace the old first-table checks.
    class Doublings:
        @staticmethod
        def write(name, *args):
            if not name.startswith((prefix+"TableBase", prefix+"TableRows")):
                writer.write(name, *args)

    tables.tests(Doublings, kind)
    for j, (off, size) in enumerate(generate.PARTS):
        body = tables.every(f"row{j}", f"cfg.rowOK rowL rowA rowB (Nat.add {off} p)", size)
        body += tables.every(f"base{j}", f"every (Spec.cellOK VC0 rowA rowB (Nat.add {off} p)) 200", size)
        writer.write(f"{prefix}TableStart{j}", [prefix+"Settings", prefix+"TableConstants", prefix+"Table0"],
                     body, kind.space, kind.also)

    _, v1, _, v3 = data["v"]
    rows = " ".join(f"(every_eq.1 row{j})" for j in range(len(generate.PARTS)))
    cells = " ".join(f"(fun p hp => every_eq.1 (every_eq.1 base{j} p hp))" for j in range(len(generate.PARTS)))
    chain = "h"
    for j in range(cfg.LEVELS):
        chain = f"level_step HN hs hM level{j} ({chain})"
    body = f"""{tables.joined(kind)}
theorem lower {{e : ℝ}} (he : 0 < e) (h1 : e ≤ {cfg.TOP}) (HW : HeldW e E₀ w₁ w₂ d₀)
    (HN : HeldN e he) (n : ℕ) (v : Cube n → ℝ) :
    {cfg.TARGET} * (v ⬝ᵥ v) ≤ KitaevCut.q (D e n) v := by
  refine chain_lower he h1 HW HN (V0 := VC0) (V8 := VC{cfg.LEVELS}) (m := {data["closed"]})
    (fun s B M hs hs' hB hM k => ?_) (fun s B M hs hM h => ?_)
    (by norm_num) (by norm_num) (ev2 closed_ok) n v
  · exact pairs (S := cfg) HW HN (by norm_num [cfg, E₀]) (by norm_num [cfg, d₀])
      rfl rfl rfl rfl hs hs' hB hM
      (U := rowL) (A := rowA) (T := rowB) (v1 := {v1}) (v3 := {v3})
      (by norm_num [cfg, E₀]) (by norm_num [cfg, E₀, w₁])
      (all_counts (P := fun i => cfg.rowOK rowL rowA rowB i = true) {rows})
      (all_counts (P := fun i => ∀ q < 200, Spec.cellOK VC0 rowA rowB i q = true) {cells})
      (Nat.le_of_ble_eq_true first_ok) (Nat.le_of_ble_eq_true last_ok)
      (fun q hq => Nat.le_of_ble_eq_true (every_eq.1 edge_ok q hq)) k
  · exact {chain}
"""
    names = [n for n in writer.names if n.startswith((prefix+"TableRange", prefix+"TableStep", prefix+"TableStart"))]
    writer.write(prefix+"Tables", [prefix+"TableEnds", *names], body, kind.space, kind.also + " Window Cert")


def configure(out, jobs, resume):
    build = Build(jobs, resume)
    build.out, build.obj = out, out / "out"
    build.obj.mkdir(parents=True, exist_ok=True)
    build.env["LEAN_PATH"] = str(build.obj) + os.pathsep + build.env["LEAN_PATH"]
    return build


def add_tables(build, cfg):
    library(build, cfg)
    writer = certificates.Writer(build.out)
    table_files(writer, cfg)
    for module in writer.names:
        build.module(module)


def add_nodes(build, endpoint):
    writer = certificates.Writer(build.out)
    # The original generators take their inputs from the submission directory.
    old_read = certificates.read
    with patch.object(certificates, "read", lambda key: old_read(key, HERE)):
        certificates.cut(writer, "W"+endpoint)
        certificates.noise(writer, "N"+endpoint)
    for module in writer.names:
        build.module(module)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--out", type=Path, default=ROOT / ".lake" / "count")
    parser.add_argument("--resume", action="store_true")
    parser.add_argument("--first-only", action="store_true", help="stop at ε = 33/500")
    parser.add_argument("--upper-only", action="store_true",
                        help="skip the final combination with the spin proof")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("at least one job is required")
    base = ROOT / ".lake" / "theorem1" / "out"
    required = ["Zero", "ProofAudit", "W062Good", "N062Good"]
    if not args.first_only:
        required.append("FiniteReturn")
        if not args.upper_only:
            required.append("RootLimit")
    previous = [base / f"{name}.olean" for name in required]
    for obj in previous:
        if not obj.exists():
            raise SystemExit(f"Missing {obj}. Run checks/theorem1.py first.")
    build = configure(args.out.resolve(), args.jobs, args.resume)
    common(build)
    add_nodes(build, "066")
    add_tables(build, settings)
    build.copy(HERE.parent / "interval" / "RootDistance.lean")
    build.copy(HERE / "CountNodes.lean")
    build.jobs["CountNodes"].inputs.extend(previous[2:4])
    build.copy(HERE / "CountInterval.lean", again=True)

    if not args.first_only:
        add_nodes(build, "068")
        add_tables(build, reach)
        build.copy(HERE / "ReachNodes.lean")
        build.copy(HERE / "ReachInterval.lean", again=True)
        build.copy(HERE / "ReachWindow.lean", again=True)
        if not args.upper_only:
            build.copy(HERE / "ReachBracket.lean", again=True)
    build.run()
    (build.out / "modules.txt").write_text("".join(name + "\n" for name in build.jobs))


if __name__ == "__main__":
    main()
