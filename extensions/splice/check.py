"""Build and replay the one-pin threshold and comparison theorems."""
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

MODULES = ['CutPin', 'SpliceArm', 'SpliceEigen', 'SpliceTwin', 'SpliceProduct', 'SpliceCross', 'SpliceBound', 'SpliceCriterion', 'SpliceRate', 'SpliceSignal', 'SpliceInterval']
STATEMENTS = [
    'arm_zero', 'arm_succ', 'has_site', 'exists_arm',
    'arm_positive', 'arm_unique', 'arm_left', 'growth',
    'grow', 'vacuum', 'singles_nonneg', 'ratio',
    'signed_lower', 'lower_of_eigen', 'bottom_of_eigen', 'positive_good',
    'other_site', 'other_pos', 'compare', 'twin',
    'join_eq', 'coupled_sq', 'coupled_tr', 'split_tr',
    'split_sq', 'split_neg', 'interface', 'tensor_at',
    'tensor_mul', 'separated', 'slide_tr', 'slide_zero',
    'slide_one', 'slide_square', 'slide_control', 'slide_connected',
    'slide_good', 'slide_unique', 'crossing', 'split_norm',
    'two_arms', 'strict', 'singleton_bound', 'cut_trial',
    'density_bound', 'bounded_forces_zero', 'arm_value', 'zero_iff',
    'positive_iff', 'zero_iff_ratio', 'growing', 'zero_iff_bounded_ratios',
    'positive_growth', 'upper_trial', 'lower_trial', 'lower_cut',
    'finite_error', 'signed_signal', 'signal_eq', 'signal_ge',
    'signal_strict', 'signal_test', 'bounded_signal', 'signal_error',
    'signal_limit', 'compare_positive', 'compare_zero', 'propagate_zero',
    'single_of_tail', 'interval_iff', 'single_of_monotone',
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
        base = ROOT / "extensions/neighborhood" if key == "CutPin" else HERE
        src = base / (key + ".lean")
        cmd = ["lean", "-j1", "-R", str(base), "-o", str(out / (key + ".olean")), str(src)]
        text = local.runner.launch(cmd, ROOT, env, log / (key + ".build"))
        if text.strip():
            raise RuntimeError(f"Unexpected compiler messages for {key}\n{text[:1500]}")
        cmd = ["lean", "-s65536", "--run", "checks/Replay.lean", "--module", key]
        text = local.runner.launch(cmd, ROOT, env, log / (key + ".replay"))
        count += local.check_replay(text, key)
        records.append(text)
    keys = ["Theory.KitaevCut.Unpin.crossing"] + ["Theory.KitaevCut.Splice." + k for k in keys]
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
        os.nice(max(0, 19 - os.nice(0)))
    if args.out:
        if args.out.exists():
            ap.error("Choose a fresh output directory")
        verify(args.out.resolve())
    else:
        with tempfile.TemporaryDirectory(prefix="b28-splice-") as folder:
            verify(Path(folder))


if __name__ == "__main__":
    main()
