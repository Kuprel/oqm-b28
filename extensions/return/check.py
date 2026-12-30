"""Build and replay the vacuum return tests for a single transition."""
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
    'WalkTest', 'WalkPencil', 'WalkInteger', 'ReturnEstimate',
    'ReturnVacuum', 'ReturnRoot', 'ReturnTest', 'ReturnPolynomial',
    'ReturnSigns', 'ReturnCompact', 'ReturnInterval', 'ReturnPositive',
    'ReturnPaths', 'ReturnDefect', 'ReturnLower', 'ReturnProfile',
    'ReturnOrder',
]
STATEMENTS = [
    'contraction', 'iter_le', 'iter_ge', 'mass_pos',
    'top_eq', 'top_pos', 'symmetry', 'expansion',
    'semidefinite', 'ceiling', 'sandwich', 'entry',
    'from_small_loss', 'to_small_loss', 'strict_zero', 'passed_of_zero',
    'bound_of_passed', 'zero_of_frequent', 'zero_iff_all', 'zero_iff_frequent',
    'eval_matrix', 'eval_returns', 'eval_reference', 'eval_witness',
    'order_matrix', 'bound_run', 'degree_returns', 'degree_reference',
    'degree_witness', 'witness_nonpos', 'zero_iff_negative', 'eventual_positive',
    'sign_reversal', 'single_of_split', 'vacuum_fixed', 'zero_value',
    'negative_zero', 'compact_failure', 'uniform_sign', 'uniform_tail',
    'before', 'single_iff_certificate', 'cover_of_splits', 'Positive.add',
    'Positive.mul', 'positive_one', 'positive_X', 'positive_dot',
    'affine_value', 'positive_affine', 'kernel_nonneg', 'matrix_positive',
    'positive_origin', 'positive_direction', 'positive_source', 'positive_action',
    'positive_path', 'positive_return', 'positive_number', 'positive_base',
    'agrees', 'eval_base', 'eval_path', 'even_path',
    'kernel_eq', 'move', 'loss', 'positive_remainder',
    'telescoping', 'defect', 'bounded', 'first_two',
    'vacuum_cost', 'diagonal_dominates', 'no_move', 'lower',
    'positive_coeff', 'binomial', 'reference_pos', 'range_profile',
    'profile_start', 'profile_end', 'witness_coeff', 'profile_order',
    'falling_of_concave', 'falling_global', 'split_of_falling', 'single_of_falling',
    'single_of_concave', 'rise_if_multiple',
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
        elif key.startswith("Walk"):
            base = ROOT / "extensions/walk"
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
    keys = ["Theory.KitaevCut.Return." + k for k in keys]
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
        with tempfile.TemporaryDirectory(prefix="b28-return-") as folder:
            verify(Path(folder))


if __name__ == "__main__":
    main()
