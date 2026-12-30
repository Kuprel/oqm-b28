"""Build and replay the first-bond test for a single transition."""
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

MODULES = [
    'CutPin', 'SpliceArm', 'SpliceEigen', 'SpliceTwin',
    'SpliceProduct', 'SpliceCross', 'SpliceBound', 'SpliceCriterion',
    'SpliceRate', 'SpliceSignal', 'SpliceInterval', 'CutDirection',
    'FallEnergy', 'FallPair', 'FallWindow', 'FallTest',
    'FallSign', 'RelativeDrop', 'BoundaryError', 'BoundaryInsert',
    'BoundaryPair', 'BoundaryGrid', 'BoundaryRational', 'BoundaryTest',
    'BoundaryZero', 'BoundaryLocal',
]
STATEMENTS = [
    'total_eq', 'add_pin', 'cut_compare', 'scale_limit',
    'bounded_error', 'block_error', 'insert_eq', 'insert_end',
    'insert_good', 'state_good', 'state_positive', 'inserted_zero',
    'inserted_end', 'vary', 'insert_symm', 'endpoint',
    'signed_mono', 'signed_pos', 'inserted_mono', 'insert_anti',
    'deficit_eq', 'deficit_bounds', 'trial', 'deficit_sq',
    'point_zero', 'point_end', 'point_diff', 'point_nonneg',
    'right_points', 'row_error', 'row_nonneg', 'grid_nonneg',
    'upper_grid', 'lower_grid', 'grid_error', 'small_pair',
    'continuous_at', 'rational_pair', 'large_grids', 'obstruction',
    'single_iff_tests', 'total_mono', 'total_bounded', 'sum_squares',
    'saturated', 'bond_limit', 'point_range', 'small_block',
    'persistent_deficit', 'zero_iff_bond', 'compare_row', 'compare_grid',
    'tests_of_comparison', 'single_iff_comparison', 'single_of_bond_order',
]


def verify(work):
    log = work / "log"
    out = work / "out"
    out.mkdir(parents=True)
    log.mkdir()
    names = MODULES.copy()
    keys = STATEMENTS.copy()
    env = local.runner.env_for(work)
    print(subprocess.check_output(["lean", "--version"], text=True).strip(), flush=True)
    records = []
    count = 0
    for key in names:
        print(f"Checking {key}", flush=True)
        if key == "CutPin":
            base = ROOT / "extensions/neighborhood"
        elif key == "CutDirection":
            base = ROOT / "extensions/localize"
        elif key.startswith("Splice"):
            base = ROOT / "extensions/splice"
        elif key.startswith("Fall"):
            base = ROOT / "extensions/descent"
        elif key == "RelativeDrop":
            base = ROOT / "extensions/relative"
        else:
            base = HERE
        src = base / (key + ".lean")
        cmd = ["lean", "-j1", "-R", str(base), "-o", str(out / (key + ".olean")), str(src)]
        text = local.runner.launch(cmd, ROOT, env, log / (key + ".build"))
        if text.strip():
            raise RuntimeError(f"Unexpected compiler messages for {key}\n{text[:1500]}")
        cmd = ["lean", "-s65536", "--run", "checks/Replay.lean", "--module", key]
        text = local.runner.launch(cmd, ROOT, env, log / (key + ".replay"))
        count += local.check_replay(text, key)
        records.append(text)
    keys = ["Theory.KitaevCut.Boundary." + k for k in keys]
    audit = work / "Audit.lean"
    audit.write_text("import " + names[-1] + "\n\n" +
                     "".join(f"#print axioms {k}\n" for k in keys))
    text = local.runner.launch(["lean", "-j1", str(audit)], ROOT, env, log / "axioms.txt")
    lines = re.sub(r",\n +", ", ", text).strip().splitlines()
    def axioms(k):
        return local.STANDARD
    if lines != [f"'{k}' depends on axioms: {axioms(k)}" for k in keys]:
        raise RuntimeError(f"Unexpected axiom list\n{text}")
    result = (f"Replayed {len(names)} modules and {count} declaration types. "
              f"No skipped entries. Checked {len(keys)} axiom lists.\n")
    (log / "replay.log").write_text("".join(records) + result)
    print(result, end="")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out", type=Path, help="A fresh directory for objects and logs")
    args = ap.parse_args()
    if not (ROOT / "checks/Replay.lean").is_file():
        ap.error("Run from the B28 project root")
    if hasattr(os, "nice"):
        os.nice(max(0, 10 - os.nice(0)))
    if args.out:
        if args.out.exists():
            ap.error("Choose a fresh output directory")
        verify(args.out.resolve())
    else:
        with tempfile.TemporaryDirectory(prefix="b28-boundary-") as folder:
            verify(Path(folder))


if __name__ == "__main__":
    main()
