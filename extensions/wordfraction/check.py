"""Rebuild dependencies, audit statements and replay the retained fraction of a signed product."""

import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = Path.cwd()
GROUPS = (('localize', ('CutDirection',)),)
GROUPS = GROUPS + (('turn', ('TurnRoots', 'TurnSign', 'TurnPair', 'TurnSize', 'TurnBoundary', 'TurnChain', 'TurnVariation', 'TurnRare', 'TurnEnd', 'TurnTest', 'TurnBounds')),)
GROUPS = GROUPS + (('onefield', ('OneFieldStep', 'OneFieldSpin', 'OneFieldPair', 'OneFieldEnd', 'OneFieldCross', 'OneFieldAgain', 'OneFieldInside', 'OneFieldStrict', 'OneFieldTest',)),)
GROUPS = GROUPS + (('kink', ('KinkTail', 'KinkCharge', 'KinkProject', 'KinkBudget', 'KinkMass', 'KinkTest',)),)
GROUPS = GROUPS + (('reflectcut', ('ReflectCutBlock', 'ReflectCutCopy', 'ReflectCutInsert', 'ReflectCutWalsh', 'ReflectCutCharge', 'ReflectCutGround', 'ReflectCutHalf', 'ReflectCutPrefix',)),)
GROUPS = GROUPS + (('split', ('PositiveDirection',)),)
GROUPS = GROUPS + (('tiltfield', ('TiltFieldDirection', 'TiltFieldBlock', 'TiltFieldWeight', 'TiltFieldPositive', 'TiltFieldCompact', 'TiltFieldMiddle', 'TiltFieldFar', 'TiltFieldZero', 'TiltFieldInverse', 'TiltFieldTest',)),)
GROUPS = GROUPS + (('mirrorsite', ('MirrorSiteSpin', 'MirrorSitePair', 'MirrorSiteHalf', 'MirrorSiteTest',)),)
GROUPS = GROUPS + (('bondmoment', ('BondMomentStep', 'BondMomentPair', 'BondMomentStrip', 'BondMomentSum', 'BondMomentOrder', 'BondMomentTest',)),)
GROUPS = GROUPS + (('markedoverlap', ('MarkedOverlapBasis', 'MarkedOverlapTail', 'MarkedOverlapTest', 'MarkedOverlapPair', 'MarkedOverlapJump', 'MarkedOverlapCenter', 'MarkedOverlapMean',)),)
GROUPS = GROUPS + (('weakbond', ('WeakBondMatrix', 'WeakBondSite', 'WeakBondLift', 'WeakBondPair', 'WeakBondBound', 'WeakBondSign', 'WeakBondReturn', 'WeakBondMinimum', 'WeakBondTest',)),)
GROUPS = GROUPS + (('neighborhood', ('CutPin',)), ('splice', ('SpliceArm','SpliceTwin','SpliceEigen','SpliceProduct')))
GROUPS = GROUPS + (('weakarm', ('WeakArmSplit', 'WeakArmEnergy', 'WeakArmMix', 'WeakArmGap', 'WeakArmLimit', 'WeakArmTest',)),)
GROUPS = GROUPS + (('partialbasis', ('PartialBasisLeft', 'PartialBasisMatrix', 'PartialBasisAngle', 'PartialBasisSector', 'PartialBasisBond', 'PartialBasisTest',)),)
GROUPS = GROUPS + (('anchorangle', ('AnchorAngleDual', 'AnchorAngleSwap', 'AnchorAnglePair', 'AnchorAngleSign', 'AnchorAngleRotate', 'AnchorAnglePositive', 'AnchorAngleRows', 'AnchorAngleRaw', 'AnchorAngleLine', 'AnchorAngleTest',)),)
GROUPS = GROUPS + (('anchorpower', ('AnchorPowerDiagonal', 'AnchorPowerShift', 'AnchorPowerEnergy', 'AnchorPowerOrbit', 'AnchorPowerLimit', 'AnchorPowerMoment', 'AnchorPowerTest',)),)
GROUPS = GROUPS + (('powerwords', ('PowerWordsBlocks', 'PowerWordsChoose', 'PowerWordsSeeds', 'PowerWordsWitness', 'PowerWordsTest', 'PowerWordsRange',)),)
GROUPS = GROUPS + (('wordlength', ('WordLengthBits', 'WordLengthFourier', 'WordLengthSteps', 'WordLengthSums', 'WordLengthImage', 'WordLengthCone', 'WordLengthDot', 'WordLengthMark', 'WordLengthSign', 'WordLengthFlip', 'WordLengthBudget', 'WordLengthLetter', 'WordLengthWord', 'WordLengthPair', 'WordLengthMix',)),)
MODULES = ('WordFractionCone', 'WordFractionSplit', 'WordFractionLetter', 'WordFractionWord', 'WordFractionCross', 'WordFractionPair', 'WordFractionTotal', 'WordFractionLong', 'WordFractionSample',)


def main():
    with tempfile.TemporaryDirectory() as work:
        env = os.environ.copy()
        names = ("interval98", "twin", "localized", "field", "peak", "arc",
                 "front", "band", "credit", "lift", "depth", "count", "theorem1")
        prior = [str(ROOT / ".lake" / name / "out") for name in names]
        env["LEAN_PATH"] = os.pathsep.join([work, *prior, env["LEAN_PATH"]])
        env["LEAN_NAT_MAX_SIZE"] = "268435456"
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
        source = HERE / "WordFractionAudit.lean"
        expected = set(re.findall(r"^#print axioms (\S+)", source.read_text(), re.M))
        actual = run("-R", str(HERE), source)
        scanned = set(re.findall(r"^'(\S+)' (?:depends on axioms|does not depend on any axioms)", actual, re.M))
        dependencies = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", actual)
        allowed = {"propext", "Classical.choice", "Quot.sound"}
        if not expected or expected != scanned or any(
                {a.strip() for a in line.split(",")} - allowed for line in dependencies):
            raise SystemExit("Unexpected axiom audit")
        print("Audited", len(expected), "statements.", flush=True)
        count = 0
        for name in MODULES:
            replay = run("--run", ROOT / "checks" / "Replay.lean", "--module", name)
            result = re.search(r"Verified (\d+) declaration types", replay)
            if not result or "Unsafe or partial entries 0." not in replay or f"Kernel replay of {name} complete." not in replay:
                raise SystemExit(f"Missing replay result for {name}")
            count += int(result[1])
        print("Replayed", count, "declarations across", len(MODULES), "modules.")


if __name__ == "__main__":
    main()
