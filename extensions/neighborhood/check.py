"""Build and replay the local interval proof against one completed point proof."""
from __future__ import annotations

import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = Path.cwd()
sys.path.insert(0, str(ROOT / "extensions/below"))
import runner

COMMON = [
    "CutPin", "CutPinRing",
    "InsetLocalMargin", "InsetLocalSegment", "InsetLocalCharge",
    "InsetLocalAlgebra", "InsetLocalVariation", "InsetLocalEven",
    "InsetLocalWindow", "InsetLocalExistence", "InsetLocalZero", "InsetLocalRing",
]
PROOFS = {"below": ("635", "StrictPoint"), "certified": ("43", "WindowCertified")}
STANDARD = "[propext, Classical.choice, Quot.sound]"


def check_base(base, work):
    source = ROOT / "extensions" / base
    files = ["sources.json", "witness.json", "tables.json"]
    if base == "certified":
        files.append("support.json")
    h = hashlib.sha256()
    for name in files:
        h.update((source / name).read_bytes())
    h.update((ROOT / "lean-toolchain").read_bytes())
    if (work / "inputs.sha256").read_text().strip() != h.hexdigest():
        raise ValueError("The selected work directory does not match this proof")
    if not (work / "out/InsetWaveResult.olean").is_file():
        raise ValueError("Finish the point proof first")


def check_replay(text, name):
    total = re.search(r"Distinct constants (\d+)\. Unsafe or partial entries 0\.", text)
    verified = re.search(r"Verified (\d+) declaration types in the replayed kernel environment", text)
    if (not total or not verified or total[1] != verified[1] or
            f"Kernel replay of {name} complete." not in text):
        raise RuntimeError(f"Incomplete kernel replay for {name}")
    return int(verified[1])


def audit_names(ns, bracket):
    cut = "Theory.KitaevCut."
    keys = [cut + "Unpin." + name for name in (
        "crossing", "finite", "restored", "restored_iff", "positive_iff")]
    keys += [cut + "Inset.Neighborhood." + name for name in (
        "uniform_charge", "variation_bound", "residual_bound", "endpoints",
        "around", "density_near", "strict_first", "energy_interval", "strict_quantitative")]
    keys += [cut + "Inset." + ns + "." + name for name in (
        "Displays.solutions_near", "neighborhood_zero", "window_zero", "first_strict",
        "root_strict", "open_interval", "strict_ring", "all_rings", "sites_from_503")]
    if bracket:
        keys.append(cut + "Inset." + ns + ".open_bracket")
    return keys


def verify(base, point, work, bracket):
    suffix, ns = PROOFS[base]
    names = COMMON + ["InsetOpen" + suffix]
    extra = [point / "out"]
    if bracket:
        names.append("OpenBracket" + suffix)
        extra += [ROOT / ".lake" / sub / "out" for sub in ("rise", "floor", "theorem1")]
    out = work / "out"
    log = work / "log"
    out.mkdir(parents=True)
    log.mkdir()
    env = runner.env_for(work)
    env["LEAN_PATH"] = os.pathsep.join([str(out), *map(str, extra), env["LEAN_PATH"]])
    print(subprocess.check_output(["lean", "--version"], text=True).strip(), flush=True)
    count = 0
    records = []
    for key in names:
        print(f"Checking {key}", flush=True)
        src = HERE / (key + ".lean")
        text = runner.launch(["lean", "-j1", "-R", str(HERE), "-o", str(out / (key + ".olean")),
                              str(src)], ROOT, env, log / (key + ".build"))
        if text.strip():
            raise RuntimeError(f"Unexpected compiler messages for {key}\n{text[:1500]}")
        text = runner.launch(["lean", "-s65536", "--run", "checks/Replay.lean", "--module", key],
                             ROOT, env, log / (key + ".replay"))
        count += check_replay(text, key)
        records.append(text)
    keys = audit_names(ns, bracket)
    audit = work / "Audit.lean"
    audit.write_text(f"import {names[-1]}\n\n" + "".join(f"#print axioms {key}\n" for key in keys))
    text = runner.launch(["lean", "-j1", str(audit)], ROOT, env, log / "axioms.txt")
    lines = re.sub(r",\n +", ", ", text).strip().splitlines()
    if lines != [f"'{key}' depends on axioms: {STANDARD}" for key in keys]:
        raise RuntimeError(f"Unexpected axioms\n{text[:1800]}")
    msg = (f"Base {base}. Replayed {len(names)} modules and {count} declaration types. "
           f"No skipped entries. Checked {len(keys)} axiom lists.\n")
    (log / "replay.log").write_text("".join(records) + msg)
    print(msg, end="", flush=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--base", choices=[k for k in PROOFS if (ROOT / "extensions" / k).is_dir()], required=True)
    ap.add_argument("--work", type=Path, required=True, help="Completed point proof work directory")
    ap.add_argument("--bracket", action="store_true", help="Include the lower bound from RiseTotal")
    ap.add_argument("--out", type=Path, help="Keep this run in a new directory")
    args = ap.parse_args()
    point = args.work.resolve()
    check_base(args.base, point)
    if args.out is not None:
        if args.out.exists():
            raise ValueError("Choose a new output directory")
        verify(args.base, point, args.out.resolve(), args.bracket)
    else:
        with tempfile.TemporaryDirectory(prefix="b28-open-") as tmp:
            verify(args.base, point, Path(tmp), args.bracket)


if __name__ == "__main__":
    main()
