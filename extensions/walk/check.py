"""Build and replay the finite power test for a single transition."""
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
    'FallSign', 'MomentPower', 'MomentTest', 'MomentPoly',
    'MomentSigns', 'MomentCompact', 'MomentInterval', 'MomentPair',
    'CutLocation', 'CutWalsh', 'WalkSeed', 'WalkNorm',
    'WalkPower', 'WalkRatio', 'WalkRate', 'WalkPair',
    'WalkTest', 'WalkPencil', 'WalkInteger', 'WalkSigns',
]
STATEMENTS = [
    'flat_row', 'squared_mass', 'vacuum_lower', 'seed',
    'antiform', 'cross_bound', 'energy_height', 'step_symm',
    'step_form', 'step_pos', 'backward', 'backward_power',
    'retained', 'half', 'attenuate', 'power_bound',
    'rate_pos', 'step_eigen', 'run_bound', 'run_energy',
    'unit', 'cost_normal', 'error_bound', 'affine_arm',
    'start', 'commute', 'charge_run', 'response_pair',
    'response_normal', 'direction_test', 'error_small', 'negative_pairs',
    'single_of_pairs', 'single_of_diagonal', 'pencil', 'eval_atInt',
    'eval_delta', 'eval_symbol', 'eval_shift', 'eval_origin',
    'eval_action', 'eval_form', 'dot_bound', 'action_bound',
    'degree_origin', 'order_sub', 'order_delta', 'order_shift',
    'iter_bound', 'degree', 'pass_nonneg', 'single_of_coefficients',
    'single_of_square', 'negative_coefficient',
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
        elif key.startswith("Moment"):
            base = ROOT / "extensions/momentsum"
        elif key in ("CutDirection", "CutLocation", "CutWalsh"):
            base = ROOT / "extensions/localize"
        elif key.startswith("Fall"):
            base = ROOT / "extensions/descent"
        elif key.startswith("Splice"):
            base = ROOT / "extensions/splice"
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
    keys = ["Theory.KitaevCut.Walk." + k for k in keys]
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
        with tempfile.TemporaryDirectory(prefix="b28-walk-") as folder:
            verify(Path(folder))


if __name__ == "__main__":
    main()
