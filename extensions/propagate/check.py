"""Build and replay the propagation of the first-bond response."""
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
    'PropagationGap', 'PropagationNear', 'PropagationCount', 'PropagationSparse',
]
STATEMENTS = [
    'contact_at', 'contact', 'dup_tr', 'dup_one',
    'dup_zero', 'dup_mul', 'dup_add', 'dup_scale',
    'dup_sub', 'dup_le', 'dup_front', 'bit_first',
    'edge_first', 'edge_step', 'bit_tr', 'bit_sq',
    'bit_nonneg', 'bits_comm', 'bit_edge', 'bit_pos',
    'edge_nonneg', 'Bound.mono', 'Bound.add', 'Bound.neg',
    'Bound.scale', 'bound_flip', 'Bound.left', 'Bound.right',
    'bound_zero', 'bound_blocks', 'Bound.alt', 'Bound.low',
    'alt_mul', 'mul_alt', 'alt_add', 'alt_front',
    'homogeneous', 'charge_tr', 'charge_step', 'firstPart_bound',
    'anti_bit', 'anti_edge', 'expectation', 'peel',
    'one_pos', 'layer_le', 'layer_ge', 'field_pos',
    'strip_zero', 'strip_nn', 'strip_lower', 'envelope_step',
    'envelope_sum', 'strip_upper', 'rest_step', 'rest_tr',
    'rest_neg', 'rest_comm', 'rest_ground', 'rest_bit',
    'cost_mono', 'cost_nonneg', 'allowance_nonneg', 'envelope_bound',
    'strip_bound', 'response_nonneg', 'pushes', 'rescale',
    'response_step', 'join_charge', 'front_tr', 'back_tr',
    'anticommute', 'bridge_tr', 'bridge_square', 'front_lower',
    'back_pair', 'two_unit', 'bridge_norm', 'block_bound',
    'front_start', 'front_step', 'row_start', 'bit_sum',
    'row_step', 'P_abs', 'front_abs', 'front_le',
    'allowance_pos', 'response_quadratic', 'shrink_pos', 'threshold_pos',
    'response_small', 'small_bit', 'row_expectation', 'small_block_energy',
    'at_boundary', 'small_bond_energy', 'gap_of_block', 'large_block',
    'uniform_gap', 'nonnegative', 'zero_of_small', 'zero_iff_fixed',
    'zero_iff_uniform_chain', 'near_zero', 'fixed_rational', 'successes_full',
    'successes_cost', 'successes_sparse', 'frequency_of_single', 'single_iff_frequent',
    'single_iff_homogeneous', 'single_iff_one_coefficient',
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
    keys = ["Theory.KitaevCut.Propagation." + k for k in keys]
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
        with tempfile.TemporaryDirectory(prefix="b28-propagate-") as folder:
            verify(Path(folder))


if __name__ == "__main__":
    main()
