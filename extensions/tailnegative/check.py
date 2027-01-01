"""Rebuild dependencies, audit statements and replay the negative conditional average at 23 sites."""

import os
import shutil
import sys
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = Path.cwd()
GROUPS = (('localize', ('CutDirection',)),)
GROUPS = GROUPS + (
            ("sourcepoly", ["SourcePolySource", "SourcePolyColumn", "SourcePolyRatio",
                            "SourcePolyCross", "SourcePolyTest"]),
            ("packedcut", ["PackedCutDigit", "PackedCutAction", "PackedCutZero"]),
            ("cutbarrier", ["CutBarrierOrder", "CutBarrierBand", "CutBarrierWindow",
                            "CutBarrierRoot", "CutBarrierNorm", "CutBarrierChange",
                            "CutBarrierUniform", "CutBarrierScale"]),
            ("cutbits", ["CutBitsIndex", "CutBitsMask", "CutBitsParity", "CutBitsFlip",
                         "CutBitsSum", "CutBitsEval", "CutBitsAction", "CutBitsOrder"]),
            ("cuttest", ["CutTestInteger", "CutTestBounds", "CutTestBox", "CutTestSlope",
                         "CutTestGap", "CutTestLoad"]),
        )
GROUPS = GROUPS + (('cutblocks', ('CutShiftMask', 'CutShiftCharge', 'CutBlocksAxes', 'CutBlocksAction', 'CutBlocksBias', 'CutBlocksInput', 'CutBlocksBox', 'CutBlocksEquality', 'CutBlocksRoot')),)
GROUPS = GROUPS + (('cutdot', ('CutDotDigit', 'CutDotProduct', 'CutDotReverse', 'CutDotExact', 'CutDotBlocks',)),)
GROUPS = GROUPS + (('turn', ('TurnRoots', 'TurnSign', 'TurnPair', 'TurnSize', 'TurnBoundary', 'TurnChain', 'TurnVariation', 'TurnRare', 'TurnEnd', 'TurnTest', 'TurnBounds')),)
GROUPS = GROUPS + (('onefield', ('OneFieldStep', 'OneFieldSpin', 'OneFieldPair', 'OneFieldEnd', 'OneFieldCross', 'OneFieldAgain', 'OneFieldInside', 'OneFieldStrict', 'OneFieldTest',)),)
GROUPS = GROUPS + (('kink', ('KinkTail', 'KinkCharge', 'KinkProject', 'KinkBudget', 'KinkMass', 'KinkTest',)),)
GROUPS = GROUPS + (('reflectcut', ('ReflectCutBlock', 'ReflectCutCopy', 'ReflectCutInsert', 'ReflectCutWalsh', 'ReflectCutCharge', 'ReflectCutGround', 'ReflectCutHalf', 'ReflectCutPrefix',)),)
GROUPS = GROUPS + (('split', ('PositiveDirection',)),)
GROUPS = GROUPS + (('tiltfield', ('TiltFieldDirection', 'TiltFieldBlock', 'TiltFieldWeight', 'TiltFieldPositive', 'TiltFieldCompact', 'TiltFieldMiddle', 'TiltFieldFar', 'TiltFieldZero', 'TiltFieldInverse', 'TiltFieldTest',)),)
GROUPS = GROUPS + (('mirrorsite', ('MirrorSiteSpin', 'MirrorSitePair', 'MirrorSiteHalf', 'MirrorSiteTest',)),)
GROUPS = GROUPS + (('bondmoment', ('BondMomentStep', 'BondMomentPair', 'BondMomentStrip', 'BondMomentSum', 'BondMomentOrder', 'BondMomentTest',)),)
GROUPS = GROUPS + (('cutseq', ('CutSeqStart', 'CutSeqSmall', 'CutSeqLarge', 'CutSeqResult')),)
GROUPS = GROUPS + (('risebits', ('RiseBitsRadius', 'RiseBitsSign', 'RiseBitsError', 'RiseBitsApprox')),)
GROUPS = GROUPS + (("cutfast", ("CutFastLoad",)), ("cutgrid", ("CutBlocksData",)),)
GROUPS = GROUPS + (("cutplus", ("CutPlusN22",)),)
GROUPS = GROUPS + (('prefix', ('PrefixBlock', 'PrefixChain', 'PrefixSeparate', 'PrefixVectors')),)
MODULES = ('TailNegativeInterval', 'TailNegativeBeam', 'TailNegativeSum', 'TailNegativeCert', 'TailNegativeCase', 'TailNegativeMean', 'TailNegativeTree', 'TailNegativeBoth', 'TailNegativeSamples', 'TailNegativeResult',)


def main():
    with tempfile.TemporaryDirectory() as work:
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join([work, env["LEAN_PATH"]])
        env["LEAN_NUM_THREADS"] = "1"

        def run(*args):
            cmd = ["lean", "-j1", *args]
            p = subprocess.run(cmd, cwd=ROOT, env=env, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, text=True, check=False)
            print(p.stdout, end="", flush=True)
            if p.returncode or "sorryAx" in p.stdout or "warning:" in p.stdout or "PANIC" in p.stdout:
                raise SystemExit(f"Failed {cmd}")
            return p.stdout

        generated = ["cutplus"]
        groups = GROUPS + ((None, MODULES),)
        for folder, modules in groups:
            source = ROOT / "extensions" / folder if folder else HERE
            if folder in generated:
                subprocess.run([sys.executable, "-B", source / "prepare.py", work],
                               cwd=ROOT, env=env, check=True)
                for mod in modules:
                    shutil.copyfile(source / (mod + ".lean"), Path(work) / (mod + ".lean"))
                source = Path(work)
            for name in modules:
                print("Checking", name, flush=True)
                run("-R", str(source), "-o", Path(work) / (name + ".olean"), source / (name + ".lean"))
        source = HERE / "TailNegativeAudit.lean"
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
