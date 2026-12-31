"""Build and replay the summability criterion for the boundary derivative."""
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
    'SusceptibilityComparison', 'AmplifiedMass', 'AmplifiedPair', 'AmplifiedOrder',
    'AmplifiedPower', 'AmplifiedConstants', 'AmplifiedSeries', 'AmplifiedHarmonic',
    'AmplifiedTransition',
]
STATEMENTS = [
    'modified_tr', 'modified_ground', 'stronger_eq', 'stronger_tr',
    'raised_low', 'stronger_low', 'stronger_neg', 'weight_eq',
    'wave_eq', 'weight_pos', 'wave_pos', 'weight_le',
    'wave_charge', 'pairing', 'cap_pos', 'rescaled_bound',
    'barrier_maximum', 'rate_pos', 'rate_lt_one', 'barrier_weight',
    'potential_order', 'ratio_step', 'potential_majorant', 'loss_control',
    'growth_pos', 'level_formula', 'level_le_growth', 'bracket_power',
    'absorb_power', 'boost_pos', 'boost_gap', 'cap_le_nineteen',
    'rate_le', 'growth_le', 'twelfth_power', 'thirteenth_power',
    'increment', 'square_lower', 'block_increment', 'block',
    'partial_zero', 'normalized_bound', 'series_control', 'zero_of_summable',
    'zero_iff_summable', 'summable_of_rate', 'exists_rate', 'some_power',
    'degree_pos', 'degree_eq', 'summable_loss', 'divergent',
    'finite_weight', 'divergent_of_eventual', 'infinite_weight', 'harmonic_tails',
    'nearby_failure', 'harmonic_obstruction', 'single_iff_harmonic', 'single_of_polynomial_comparison',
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
        elif key.startswith("Susceptibility"):
            base = ROOT / "extensions/susceptibility"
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
    keys = ["Theory.KitaevCut.Amplified." + k for k in keys]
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
        with tempfile.TemporaryDirectory(prefix="b28-amplified-") as folder:
            verify(Path(folder))


if __name__ == "__main__":
    main()
