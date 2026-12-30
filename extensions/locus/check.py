"""Build and replay the limit of the negative coefficient sets."""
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
    'ReturnOrder', 'LocusBinomial', 'LocusScale', 'LocusMode',
    'LocusTilt', 'LocusMixture', 'LocusMargin', 'LocusMark',
    'LocusNear', 'LocusEnergy', 'LocusConvergence', 'LocusEndpoint',
    'LocusBridge', 'LocusGap', 'LocusDecision',
]
STATEMENTS = [
    'weight_nonneg', 'total', 'weight_le_one', 'node_mem',
    'size_real', 'size_pos', 'range_card', 'parameter_mem',
    'physical_mem', 'physical_decreasing', 'of_parameter', 'coordinate_mem',
    'of_coordinate', 'find_parameter', 'zero_mem', 'density_cont',
    'closed', 'adjacent', 'node_eq', 'at_mode',
    'mode_lower', 'tilt_factor', 'tilt', 'exponent',
    'concentration', 'exp_four', 'far_weight', 'profile_bounds',
    'parameter_weight', 'term', 'average_eq', 'term_le_average',
    'gain', 'gain_at_zero', 'margin', 'margin_sum',
    'mark_iff', 'mark_bound', 'mark_lt', 'origin',
    'zero_row', 'row_mem', 'uniform_bound', 'little_tail',
    'nowhere', 'nearby', 'loss_limit', 'signal_bound',
    'density_bound', 'eventually_near', 'exclude', 'eventually_close',
    'convergence', 'right_marked', 'right_mem', 'node_order',
    'le_right', 'last_zero', 'right_limit', 'endpoint_limit',
    'narrow_iff', 'missing', 'cross', 'full_iff',
    'eventually_thin', 'hole', 'eventually_wide', 'single_iff',
    'single_of_linear',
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
        elif key.startswith("Return"):
            base = ROOT / "extensions/return"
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
    keys = ["Theory.KitaevCut.Locus." + k for k in keys]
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
        with tempfile.TemporaryDirectory(prefix="b28-locus-") as folder:
            verify(Path(folder))


if __name__ == "__main__":
    main()
