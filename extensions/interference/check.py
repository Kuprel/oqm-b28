"""Build and replay the joint boundary bound for periodic rings."""
from __future__ import annotations

import argparse
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = Path.cwd()
sys.path.insert(0, str(ROOT / "extensions/neighborhood"))
import check as local

MODULES = ["SurfaceMove", "SurfacePad", "SurfaceEnd", "SurfaceCertificate",
           "SurfaceWitness", "SurfaceRing", "ClosureCancel", "ClosureShift",
           "ClosureTrial", "ClosureLink", "ClosureMix", "ClosureCost", "ClosureBound",
           "ClosureSizes", "CrossAlgebra", "CrossEnds", "CrossPositive", "CrossWitness",
           "CrossTrial", "CrossControl", "CrossJoint", "CrossEliminate", "CrossBound",
           "CrossCompare", "CrossSizes"]
STATEMENTS = [
    "mixed_cost", "commutator", "cross_identity", "ends_anti", "end_disjoint",
    "proj_prod", "left_exterior", "right_exterior", "test_ok", "head_test",
    "prior_test", "joint_trial", "test_value", "cross_control", "direction_sq",
    "direction_cost", "direction_mix", "joint", "eliminate", "joint_aux",
    "variational", "optimized", "strictly_tighter", "criterion", "one_ring",
    "interpolate", "total", "sizes", "near_047", "near_046961",
]
BASES = {"below": "CrossBelow", "certified": "CrossWindow"}


def verify(work, base=None, point=None):
    log = work / "log"
    out = work / "out"
    out.mkdir(parents=True)
    log.mkdir()
    names = MODULES.copy()
    keys = STATEMENTS.copy()
    env = local.runner.env_for(work)
    if base is not None:
        env["LEAN_PATH"] = os.pathsep.join([str(out), str(point / "out"), env["LEAN_PATH"]])
        names.append(BASES[base])
        keys.extend(["at_point", "least_zero_bound", "from_503"])
    print(subprocess.check_output(["lean", "--version"], text=True).strip(), flush=True)
    records = []
    count = 0
    for key in names:
        print(f"Checking {key}", flush=True)
        folder = ROOT / "extensions/surface" if key.startswith("Surface") else HERE
        if key.startswith("Closure"):
            folder = ROOT / "extensions/closure"
        src = folder / (key + ".lean")
        cmd = ["lean", "-j1", "-R", str(folder), "-o", str(out / (key + ".olean")), str(src)]
        text = local.runner.launch(cmd, ROOT, env, log / (key + ".build"))
        if text.strip():
            raise RuntimeError(f"Unexpected compiler messages for {key}\n{text[:1500]}")
        cmd = ["lean", "-s65536", "--run", "checks/Replay.lean", "--module", key]
        text = local.runner.launch(cmd, ROOT, env, log / (key + ".replay"))
        count += local.check_replay(text, key)
        records.append(text)
    keys = ["Theory.KitaevBlock.Interference." + k for k in keys]
    audit = work / "Audit.lean"
    audit.write_text("import " + names[-1] + "\n\n" +
                     "".join(f"#print axioms {k}\n" for k in keys))
    text = local.runner.launch(["lean", "-j1", str(audit)], ROOT, env, log / "axioms.txt")
    lines = re.sub(r",\n +", ", ", text).strip().splitlines()
    if lines != [f"'{k}' depends on axioms: {local.STANDARD}" for k in keys]:
        raise RuntimeError(f"Unexpected axiom list\n{text}")
    result = (f"Replayed {len(names)} modules and {count} declaration types. "
              f"No skipped entries. Checked {len(keys)} axiom lists.\n")
    (log / "replay.log").write_text("".join(records) + result)
    print(result, end="")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out", type=Path, help="A fresh directory for objects and logs")
    ap.add_argument("--base", choices=list(BASES), help="Also verify an explicit instance")
    ap.add_argument("--work", type=Path, help="Trusted output directory for the selected point proof")
    args = ap.parse_args()
    if not (ROOT / "checks/Replay.lean").is_file():
        ap.error("Run from the B28 project root")
    if bool(args.base) != bool(args.work):
        ap.error("Give --base and --work together")
    if hasattr(os, "nice"):
        os.nice(max(0, 19 - os.nice(0)))
    point = None
    if args.work:
        point = args.work.resolve()
        local.check_base(args.base, point)
    if args.out:
        if args.out.exists():
            ap.error("Choose a fresh output directory")
        verify(args.out.resolve(), args.base, point)
    else:
        with tempfile.TemporaryDirectory(prefix="b28-interference-") as folder:
            verify(Path(folder), args.base, point)


if __name__ == "__main__":
    main()
