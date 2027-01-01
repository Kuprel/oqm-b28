"""Rebuild, audit and kernel replay the modules for the signed cuts through 24 free bits."""

import os
import shutil
import sys
from prepare import build
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = Path.cwd()
MODULES = ('CutMoreN24', 'CutMoreResult')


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

        dep = ROOT / "extensions" / "localize"
        run("-R", str(dep), "-o", Path(work) / "CutDirection.olean", dep / "CutDirection.lean")
        for folder, names in (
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
            ("cutseq", ["CutSeqStart", "CutSeqSmall", "CutSeqLarge", "CutSeqResult"]),
            ("cutfast", ["CutFastLoad", "CutFastN17", "CutFastN18", "CutFastResult"]),
            ("cutblocks", ["CutShiftMask", "CutShiftCharge", "CutBlocksAxes", "CutBlocksAction",
                           "CutBlocksBias", "CutBlocksInput", "CutBlocksBox", "CutBlocksEquality",
                           "CutBlocksRoot"]),
            ("cutgrid", ["CutBlocksData", "CutGridN19", "CutGridN20", "CutGridResult"]),
        ):
            dep = ROOT / "extensions" / folder
            for name in names:
                run("-R", str(dep), "-o", Path(work) / (name + ".olean"), dep / (name + ".lean"))
        prev = ROOT / "extensions" / "cutnext"
        subprocess.run([sys.executable, "-B", str(prev / "prepare.py"), work], check=True)
        for name in ("CutNextN21", "CutNextResult"):
            shutil.copyfile(prev / (name + ".lean"), Path(work) / (name + ".lean"))
            run("-R", work, "-o", Path(work) / (name + ".olean"), Path(work) / (name + ".lean"))
        prev = ROOT / "extensions" / "cutplus"
        subprocess.run([sys.executable, "-B", str(prev / "prepare.py"), work], check=True)
        for name in ("CutPlusN22", "CutPlusResult"):
            shutil.copyfile(prev / (name + ".lean"), Path(work) / (name + ".lean"))
            run("-R", work, "-o", Path(work) / (name + ".olean"), Path(work) / (name + ".lean"))
        prev = ROOT / "extensions" / "cutstep"
        subprocess.run([sys.executable, "-B", str(prev / "prepare.py"), work], check=True)
        for name in ("CutStepN23", "CutStepResult"):
            shutil.copyfile(prev / (name + ".lean"), Path(work) / (name + ".lean"))
            run("-R", work, "-o", Path(work) / (name + ".olean"), Path(work) / (name + ".lean"))
        build(work)
        for name in MODULES:
            shutil.copyfile(HERE / (name + ".lean"), Path(work) / (name + ".lean"))
            print("Checking", name, flush=True)
            run("-R", work, "-o", Path(work) / (name + ".olean"), Path(work) / (name + ".lean"))
        source = HERE / "CutMoreAudit.lean"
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
        for name in MODULES:
            replay = run("--run", ROOT / "checks" / "Replay.lean", "--module", name)
            result = re.search(r"Verified (\d+) declaration types", replay)
            if not result or "Unsafe or partial entries 0." not in replay or f"Kernel replay of {name} complete." not in replay:
                raise SystemExit(f"Missing replay result for {name}")
            count += int(result[1])
        print("Replayed", count, "declarations across", len(MODULES), "modules.")


if __name__ == "__main__":
    main()
