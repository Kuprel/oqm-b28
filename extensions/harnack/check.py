"""Build and replay the uniform adjacent-flip estimate and affinity criterion."""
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
    'BoundaryZero', 'BoundaryLocal', 'PropagationContact', 'PropagationBits',
    'PropagationForm', 'PropagationCharge', 'PropagationLayer', 'PropagationStrip',
    'PropagationCut', 'PropagationCost', 'PropagationStep', 'PropagationJoin',
    'PropagationEnergy', 'PropagationFront', 'PropagationThreshold', 'PropagationBlock',
    'PropagationGap', 'PropagationNear', 'HarnackMean', 'HarnackMix',
    'HarnackContact', 'HarnackRadius', 'HarnackStep', 'HarnackLayer',
    'HarnackMinor', 'HarnackSwitch', 'HarnackPair', 'HarnackSignal',
    'HarnackBlock', 'HarnackAffinity', 'HarnackTest', 'HarnackGrowth',
    'HarnackTransition',
]
STATEMENTS = [
    'tilt_ge', 'tilt_pos', 'square_mix', 'twice_le',
    'off_row', 'mean_pos', 'mean_sq', 'row_mix',
    'above_mix', 'Entries.add', 'Entries.zero', 'minor_add',
    'mean_lower', 'mean_upper', 'above_ground', 'above_half',
    'mix_above', 'mix_bounds', 'Order.trans', 'Order.action',
    'Entries.action', 'Entries.pos', 'Above.conjugate', 'minor_contact',
    'contact_bound', 'control', 'power_pos', 'shift_pos',
    'budget_le', 'cost_pos', 'radius_two', 'radius_pos',
    'radius_room', 'Above.mono', 'Above.add_one', 'Above.shifted',
    'Above.raise', 'shifted_ineq', 'shifted_size', 'envelope_le',
    'envelope_above', 'step', 'comparison_id', 'directional',
    'site_edge', 'split', 'bit_last', 'edge_last',
    'bit_pair', 'edge_sq', 'next_nonneg', 'next_le',
    'bit_next', 'bit_piece', 'corner_comm', 'generator_pos',
    'corner_pos', 'minor_dup', 'dup_pos', 'edge_minor',
    'delta_add', 'delta_scale', 'delta_zero', 'delta_dup',
    'delta_corner', 'corner_bound', 'single_change', 'Order.flip',
    'delta_pair', 'bump_conj', 'pair_change', 'generator_ground',
    'adjacent', 'adjacent_reverse', 'ratio_one', 'ratio_pos',
    'state_arm', 'reading_zero', 'reading_end', 'reading_nn',
    'move', 'at_distance', 'reading_le', 'deficit_lower',
    'first_response', 'first_bound', 'finite_bound', 'density_bound',
    'gap', 'affinity_pos', 'affinity_eq', 'total_upper',
    'signed_upper', 'affinity_le', 'affinity_ge', 'summable_affinity',
    'sum_affinity', 'weight_pos', 'affinity_bound', 'eventual_lower',
    'at_moving_site', 'constant_weight', 'at_fixed_site', 'harmonic_lower',
    'limit_pos', 'signed_large', 'harmonic_upper', 'harmonic_order',
    'switch', 'sums_bounded', 'compare_partial', 'compare_subsequence',
    'return_pair', 'single_iff_partial', 'single_of_subsequence', 'single_of_first',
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
        elif key.startswith("Boundary"):
            base = ROOT / "extensions/boundary"
        elif key.startswith("Propagation"):
            base = ROOT / "extensions/propagate"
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
    keys = ["Theory.KitaevCut.Harnack." + k for k in keys]
    audit = work / "Audit.lean"
    audit.write_text("import " + names[-1] + "\n\n" +
                     "".join(f"#print axioms {k}\n" for k in keys))
    text = local.runner.launch(["lean", "-j1", str(audit)], ROOT, env, log / "axioms.txt")
    lines = re.sub(r",\n +", ", ", text).strip().splitlines()
    allowed = ("[propext]", "[propext, Quot.sound]", local.STANDARD)
    def standard(key, line):
        return line == f"'{key}' does not depend on any axioms" or any(
            line == f"'{key}' depends on axioms: {a}" for a in allowed
        )
    if len(lines) != len(keys) or not all(map(standard, keys, lines)):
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
        with tempfile.TemporaryDirectory(prefix="b28-harnack-") as folder:
            verify(Path(folder))


if __name__ == "__main__":
    main()
