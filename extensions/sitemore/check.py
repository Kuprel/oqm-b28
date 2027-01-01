"""Rebuild dependencies, audit statements and replay all interior sites at 17 and 18 free bits."""

import os
import sys
import shutil
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = Path.cwd()
GROUPS = (('localize', ('CutDirection',)),)
GROUPS = GROUPS + (('turn', ('TurnRoots', 'TurnSign', 'TurnPair', 'TurnSize', 'TurnBoundary', 'TurnChain', 'TurnVariation', 'TurnRare', 'TurnEnd', 'TurnTest', 'TurnBounds')),)
GROUPS = GROUPS + (('onefield', ('OneFieldStep', 'OneFieldSpin', 'OneFieldPair', 'OneFieldEnd', 'OneFieldCross', 'OneFieldAgain', 'OneFieldInside', 'OneFieldStrict', 'OneFieldTest',)),)
GROUPS = GROUPS + (('split', ('PositiveDirection',)),)
GROUPS = GROUPS + (('tiltfield', ('TiltFieldDirection', 'TiltFieldBlock', 'TiltFieldWeight', 'TiltFieldPositive', 'TiltFieldCompact', 'TiltFieldMiddle', 'TiltFieldFar', 'TiltFieldZero', 'TiltFieldInverse', 'TiltFieldTest',)),)
GROUPS = GROUPS + (
            ("sourcepoly", ["SourcePolySource", "SourcePolyColumn", "SourcePolyRatio",
                            "SourcePolyCross", "SourcePolyTest"]),
            ("packedcut", ["PackedCutDigit", "PackedCutAction", "PackedCutZero"]),
            ("cutbarrier", ["CutBarrierOrder", "CutBarrierBand", "CutBarrierWindow",
                            "CutBarrierRoot", "CutBarrierNorm", "CutBarrierChange",
                            "CutBarrierUniform", "CutBarrierScale"]),
            ("cutbits", ["CutBitsIndex", "CutBitsMask", "CutBitsParity", "CutBitsFlip",
                         "CutBitsSum", "CutBitsEval", "CutBitsAction", "CutBitsOrder"]),
            ("cuttest", ["CutTestInteger"]),
)
GROUPS = GROUPS + (('siteproof', ('SiteProofSign', 'SiteProofLower', 'SiteProofEndpoint', 'SiteProofRoot',)),)
GROUPS = GROUPS + (
    ("halfsite", ["HalfSiteSelect", "HalfSiteProject", "HalfSiteAlgebra", "HalfSiteLift",
                  "HalfSitePair", "HalfSiteRay"]),
    ("cuttest", ["CutTestBounds", "CutTestBox", "CutTestSlope", "CutTestGap", "CutTestLoad"]),
    ("cutseq", ["CutSeqStart", "CutSeqSmall", "CutSeqLarge"]),
)
GROUPS = GROUPS + (
    ("cutseq", ["CutSeqResult"]),
    ("cutfast", ["CutFastLoad", "CutFastN17", "CutFastN18"]),
    ("sitebits", ('SiteBitsEntry', 'SiteBitsTwins', 'SiteBitsGap', 'SiteBitsResult', 'SiteBitsLoad', 'SiteBitsSmall', 'SiteBitsLarge',)),
)
MODULES = ("SiteBitsN17", "SiteBitsN18")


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

        groups = GROUPS + ((None, MODULES),)
        for folder, modules in groups:
            source = ROOT / "extensions" / folder if folder else HERE
            if folder in ("sitebits", None):
                low, high = (2, 17) if folder else (17, 19)
                subprocess.run([sys.executable, "-B", str(ROOT / "extensions" / "sitebits" / "generate.py"), work,
                                *map(str, range(low, high))], check=True)
                for name in modules:
                    shutil.copyfile(source / (name + ".lean"), Path(work) / (name + ".lean"))
                source = Path(work)
            for name in modules:
                print("Checking", name, flush=True)
                run("-R", str(source), "-o", Path(work) / (name + ".olean"), source / (name + ".lean"))
        source = HERE / "SiteMoreAudit.lean"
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
