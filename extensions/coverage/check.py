"""Rebuild, audit and kernel replay the modules for a necessary lower bound on the number of walk steps."""

import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = Path.cwd()
GROUPS = (
    ('localize', (
        'CutDirection',
    )),
    ('turn', (
        'TurnRoots', 'TurnSign', 'TurnPair',
        'TurnSize', 'TurnBoundary', 'TurnChain',
        'TurnVariation', 'TurnRare', 'TurnEnd',
        'TurnTest', 'TurnBounds',
    )),
    ('pinrow', (
        'PinRowWalk', 'PinRowCharge', 'PinRowContract',
        'PinRowLimit', 'PinRowIdle', 'PinRowEigen',
        'PinRowTail', 'PinRowTable', 'PinRowSeries',
        'PinRowOrder', 'PinRowCompare', 'PinRowDensity',
        'PinRowEscape', 'PinRowTest',
    )),
    ('hinge', (
        'HingeSignal', 'HingePairs', 'HingeDegree',
        'HingeChange', 'HingeInversion', 'HingeLimit',
        'HingeReturn',
    )),
    ('shade', (
        'ShadeCone', 'ShadeFlips', 'ShadeBlocks',
        'ShadeStable', 'ShadeReserve', 'ShadeReplace',
        'ShadeFields', 'ShadePairing', 'ShadeRatio',
        'ShadeSearch',
    )),
    ('arrow', (
        'ArrowRaise', 'ArrowCopy', 'ArrowShift',
        'ArrowPencil', 'ArrowFlux', 'ArrowLimit',
        'ArrowCompare', 'ArrowEndpoint', 'ArrowReturn',
    )),
    ('accum', (
        'AccumPowers', 'AccumRate', 'AccumWord',
        'AccumCommutator', 'AccumProduct', 'AccumLimit',
        'AccumOdds', 'AccumCount', 'AccumPairs',
        'AccumScale', 'AccumReturn',
    )),
    ('neighborhood', (
        'CutPin',
    )),
    ('splice', (
        'SpliceArm', 'SpliceEigen', 'SpliceTwin',
        'SpliceProduct', 'SpliceCross', 'SpliceBound',
        'SpliceCriterion', 'SpliceRate', 'SpliceSignal',
        'SpliceInterval',
    )),
    ('descent', (
        'FallEnergy', 'FallPair', 'FallWindow',
        'FallTest', 'FallSign',
    )),
    ('relative', (
        'RelativeDrop', 'RelativeWindow', 'RelativeTrial',
        'RelativeGround',
    )),
    ('drift', (
        'DriftShift', 'DriftExchange', 'DriftProduct',
        'DriftOdds', 'DriftCounts', 'DriftLimit',
        'DriftPin', 'DriftCost', 'DriftWindow',
        'DriftReturn', 'DriftMean', 'DriftInteger',
    )),
    ('cascade', (
        'CascadeHeight', 'CascadeDrop', 'CascadeCharge',
        'CascadeGrid', 'CascadeSum', 'CascadeLevel',
        'CascadeWindow', 'CascadeTail', 'CascadeBinary',
        'CascadeInteger', 'CascadePower',
    )),
    ('crowding', (
        'CrowdingSlope', 'CrowdingWindows', 'CrowdingSupport',
        'CrowdingCurvature', 'CrowdingMarks', 'CrowdingHeavy',
        'CrowdingUniform', 'CrowdingClash', 'CrowdingRepeat',
        'CrowdingCount', 'CrowdingReturn',
    )),
    ('zoom', (
        'ZoomBand', 'ZoomWeight', 'ZoomFees',
        'ZoomDecay', 'ZoomLong', 'ZoomSlope',
        'ZoomScale', 'ZoomLengths', 'ZoomLocal',
        'ZoomSearch', 'ZoomBracket',
    )),
    ('cluster', (
        'ClusterTilt', 'ClusterDecay', 'ClusterWindow',
        'ClusterCount', 'ClusterReturn',
    )),
    ('pairdecay', (
        'PairDecayEnvelope', 'PairDecayLoss', 'PairDecayWedge',
        'PairDecayRate', 'PairDecayRemainder', 'PairDecayArea',
        'PairDecayUniform', 'PairDecayCircle', 'PairDecayMatrices',
        'PairDecayWalk', 'PairDecayRead', 'PairDecayArc',
        'PairDecayFourier', 'PairDecayKernel', 'PairDecayCoefficient',
        'PairDecayIndividual',
    )),
    ('saddle', (
        'SaddlePowers', 'SaddleTaylor', 'SaddlePhase',
        'SaddleCorrect', 'SaddleFactor', 'SaddleLimit',
        'SaddleInverse', 'SaddleReal', 'SaddleMode',
        'SaddleContinuity', 'SaddleSlope', 'SaddleCircle',
        'SaddleGaussian', 'SaddleTail', 'SaddleExterior',
        'SaddleMarks', 'SaddleSlice', 'SaddleComparison',
        'SaddleRead', 'SaddleSurplus', 'SaddleLocal',
    )),
    ('bandlocal', (
        'BandIntegral', 'BandScale', 'BandIndex',
        'BandEnvelope', 'BandLimit', 'BandFailure',
        'BandUniform', 'BandConsecutive', 'BandBlock',
        'BandReturn', 'BandGap', 'BandCell',
        'BandDense',
    )),
    ('fixedfraction', (
        'FractionRate', 'FractionSecant', 'FractionSpread',
        'FractionForce', 'FractionShared', 'FractionRational',
        'FractionCells', 'FractionGrid',
    )),
    ('varying', (
        'MovingRadius', 'MovingBlock', 'MovingBounds',
        'MovingArc', 'MovingCorrect', 'MovingPowers',
        'MovingSlices', 'MovingSigned', 'MovingEnvelope',
        'MovingIntegral', 'MovingLocal', 'MovingRatio',
        'MovingRange', 'MovingInverse', 'MovingProfile',
        'MovingUniform', 'MovingWindow', 'MovingCells',
        'MovingRows', 'MovingTest',
    )),
    ('odds', (
        'OddsDerivative', 'OddsRange', 'OddsIdentity',
        'OddsShift', 'OddsCross', 'OddsBound',
        'OddsFourier', 'OddsPhase', 'OddsLocal',
        'OddsCounts', 'OddsLimit', 'OddsUniform',
        'OddsReference', 'OddsSign', 'OddsEnds',
        'OddsRates', 'OddsRead', 'OddsParameter',
        'OddsOutside', 'OddsInside', 'OddsRows',
        'OddsReadout', 'OddsWidth', 'OddsTest',
        'OddsRational',
    )),
)
BASE = tuple(m for _, mods in GROUPS for m in mods)
MODULES = ('CoverLift', 'CoverBudget', 'CoverHeads', 'CoverCosts', 'CoverFlip', 'CoverExchange', 'CoverRemove', 'CoverPair', 'CoverOrders', 'CoverSingle', 'CoverCounts', 'CoverRatio', 'CoverLength', 'CoverLeft', 'CoverGrowth', 'CoverNecessary')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake", type=Path, default=ROOT / ".lake",
                        help="Directory containing the verified bound modules")
    lake = parser.parse_args().lake.resolve()
    bounds = "theorem1 floor rise count depth lift credit band front arc peak field localized twin interval98"
    prior = [lake / name / "out" for name in bounds.split()]
    for path in prior:
        if not path.is_dir():
            raise SystemExit(f"Build prerequisite {path.parent.name} first")
    with tempfile.TemporaryDirectory() as work:
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join([work, *map(str, prior), env["LEAN_PATH"]])
        env["LEAN_NUM_THREADS"] = "1"

        def run(*args):
            cmd = ["lean", "-j1", *args]
            p = subprocess.run(cmd, cwd=ROOT, env=env, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, text=True, check=False)
            print(p.stdout, end="", flush=True)
            if p.returncode or "sorryAx" in p.stdout or "warning:" in p.stdout:
                raise SystemExit(f"Failed {cmd}")
            return p.stdout

        groups = GROUPS + ((None, MODULES),)
        for folder, modules in groups:
            source = ROOT / "extensions" / folder if folder else HERE
            for name in modules:
                print("Checking", name, flush=True)
                run("-R", str(source), "-o", Path(work) / (name + ".olean"), source / (name + ".lean"))
        source = HERE / "CoverAudit.lean"
        expected = set(re.findall(r"^#print axioms (\S+)", source.read_text(), re.M))
        actual = run("-R", str(HERE), source)
        scanned = set(re.findall(r"^'([^']+)' (?:depends on axioms|does not depend on any axioms)", actual, re.M))
        dependencies = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", actual)
        allowed = {"propext", "Classical.choice", "Quot.sound"}
        if not expected or expected != scanned or any(
                {a.strip() for a in line.split(",")} - allowed for line in dependencies):
            raise SystemExit("Unexpected axiom audit")
        print("Audited", len(expected), "statements.", flush=True)
        count = 0
        for name in BASE + MODULES:
            replay = run("--run", ROOT / "checks" / "Replay.lean", "--module", name)
            result = re.search(r"Verified (\d+) declaration types", replay)
            if not result or f"Kernel replay of {name} complete." not in replay:
                raise SystemExit(f"Missing replay result for {name}")
            count += int(result[1])
        print("Replayed", count, "declarations across", len(BASE + MODULES), "modules.")


if __name__ == "__main__":
    main()
