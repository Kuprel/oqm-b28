"""Build and replay the susceptibility of the first bond."""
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
    'SusceptibilitySolve', 'SusceptibilityMatrix', 'SusceptibilitySignal', 'SusceptibilityBarrier',
    'SusceptibilityClip', 'SusceptibilityLimit', 'SusceptibilityTrial', 'SusceptibilityUniform',
    'SusceptibilitySimple', 'SusceptibilityContinuity', 'SusceptibilityDerivative', 'SusceptibilityExpansion',
    'SusceptibilityComparison',
]
STATEMENTS = [
    'clip_pos', 'clip_ge', 'clip_estimate', 'invertible',
    'solve', 'maximum', 'solve_pos', 'lower_norm',
    'solve_bound', 'ground', 'value_pos', 'u_pos',
    'pair_tr', 'pair_sq', 'reversed_tr', 'mass_eq',
    'mass_tr', 'mass_low', 'mass_neg', 'mass_ground',
    'barrier_neg', 'source_pos', 'source_unit', 'source_pair',
    'potential_eq', 'response_eq', 'potential_pos', 'response_pos',
    'potential_bound', 'response_bound', 'reversed_ground', 'reverse_response',
    'loss_eq', 'loss_potential', 'loss_range', 'pair_pos',
    'pair_mono', 'potential_ge', 'loss_ge', 'barrier_low',
    'barrier_ground', 'barrier_potential', 'level_pos', 'level_bounds',
    'barrier_step', 'factor_range', 'contraction', 'excess_zero',
    'excess_bound', 'unit_dot', 'inner_bound', 'loss_le',
    'value_sq', 'small_value', 'loss_small', 'loss_gap',
    'zero_iff_loss', 'candidate_vec', 'candidate_size', 'candidate_cost',
    'trial_bound', 'improve', 'gain_bound', 'relative_le',
    'relative_small', 'zero_iff_relative', 'zero_iff_varying', 'zero_iff_gain',
    'unique_vector', 'partL_sq', 'partR_sq', 'zero_unique',
    'mulVec_limit', 'dot_limit', 'right_side', 'right_zero',
    'inserted_range', 'inserted_limit', 'signed_limit', 'charge_limit',
    'state_limit', 'first_limit', 'second_limit', 'remainder_range',
    'remainder_limit', 'second_mass', 'second_derivative', 'bond_eq',
    'bond_slope', 'deficit_slope', 'projected', 'gain_slope',
    'susceptibility_eq', 'susceptibility_slope', 'reversal', 'single_iff_no_reversal',
    'single_of_antitone',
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
    keys = ["Theory.KitaevCut.Susceptibility." + k for k in keys]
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
        with tempfile.TemporaryDirectory(prefix="b28-susceptibility-") as folder:
            verify(Path(folder))


if __name__ == "__main__":
    main()
