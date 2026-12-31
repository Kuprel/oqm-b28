"""Build and replay the sixth-power test for the boundary derivative."""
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
    'AmplifiedTransition', 'CubicEdge', 'CubicBalance', 'CubicTest',
    'CubicMoment', 'CubicHolder', 'CubicSignal', 'CubicSeries',
    'CubicComparison',
]
STATEMENTS = [
    'cubic', 'monotone', 'edge_root', 'pair_cubic',
    'sum_entry', 'symmetric_value', 'entry_le', 'balance',
    'half_sq', 'entry_pair', 'pair_sum', 'pair_upper',
    'barrier_sym', 'lower', 'quotient_nonneg', 'quotient_eq',
    'square_eq', 'norm_sq', 'moment', 'root_bound',
    'fourth_bound', 'triple', 'weighted', 'overlap',
    'finite', 'below', 'sixth', 'partial_block',
    'strict_sum', 'positive_from_partial', 'sixth_bound', 'zero_iff_sixth',
    'power_eq', 'summable_power', 'compare_zero', 'transfer',
    'single_iff_weighted', 'transfer_power', 'single_of_powers',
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
        elif key.startswith("Amplified"):
            base = ROOT / "extensions/amplified"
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
    keys = ["Theory.KitaevCut.Cubic." + k for k in keys]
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
        with tempfile.TemporaryDirectory(prefix="b28-cubic-") as folder:
            verify(Path(folder))


if __name__ == "__main__":
    main()
