"""Rebuild, audit and kernel replay the modules for the periodic comparison on rings through twelve sites."""

import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = Path.cwd()
MODULES = ('GreenPackSeed12', 'GreenPackN12', 'GreenPackDozen')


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
            if p.returncode or "sorryAx" in p.stdout or "warning:" in p.stdout:
                raise SystemExit(f"Failed {cmd}")
            return p.stdout

        single = ("RingCharacter", "RingTransform", "RingCommutation", "RingWeight", "RingComparison")
        green = ("GreenRing", "GreenOrder", "GreenPolynomial", "GreenRatio")
        walk = ("SurvivalMass", "SurvivalWalk", "SurvivalState")
        rows = tuple("GreenRows"+x for x in "Series Walk Labels Compare Limit".split())
        source = tuple("SourcePoly"+x for x in "Source Column Ratio Cross Test".split())
        packed = ("PackedCutDigit", "PackedCutAction", "PackedCutZero")
        ingredients = tuple("GreenTable"+x for x in "Loops Rows Digits Error Checks Certify Bundle Make N3 N4 N5 N6 N7 N8 N9 N10 Rings".split())
        previous = tuple("GreenPack"+x for x in "Words Base Action Limits Routes Products Cells Equation Test Batch Generate Seed11 N11 Eleven".split())
        for folder,group in (("single",single), ("green",green), ("survival",walk),
                             ("greenrows",rows), ("localize",("CutDirection",)),
                             ("sourcepoly",source), ("packedcut",packed), ("greentable",ingredients), ("greenpack",previous)):
            base = ROOT / "extensions" / folder
            for name in group:
                run("-R", str(base), "-o", Path(work) / (name + ".olean"), base / (name + ".lean"))
        for name in MODULES:
            print("Checking", name, flush=True)
            run("-R", str(HERE), "-o", Path(work) / (name + ".olean"), HERE / (name + ".lean"))
        source = HERE / "GreenPackAudit.lean"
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
            if not result or f"Kernel replay of {name} complete." not in replay:
                raise SystemExit(f"Missing replay result for {name}")
            count += int(result[1])
        print("Replayed", count, "declarations across", len(MODULES), "modules.")


if __name__ == "__main__":
    main()
