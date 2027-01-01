"""Rebuild, audit and kernel replay the modules for the limit on the compressed coefficient tables."""

import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = Path.cwd()
MODULES = ('RowsLimitLift', 'RowsLimitLabel', 'RowsLimitCompare', 'RowsLimitFinal')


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

        for folder, names in (
            ("inversecone", ["InverseConeCharge", "InverseConeDefect", "InverseConeWindow"]),
            ("coneweights", ["ConeWeightsRows", "ConeWeightsTranslate", "ConeWeightsClasses",
                             "ConeWeightsPolynomial", "ConeWeightsResponse", "ConeWeightsBound",
                             "ConeWeightsFlip", "ConeWeightsStencil"]),
            ("conesquare", ["ConeSquareGram", "ConeSquareRows", "ConeSquareReject",
                            "ConeSquareExample", "ConeSquareForm", "ConeSquareBound"]),
            ("conelimit", ["ConeLimitProduct", "ConeLimitMean", "ConeLimitCell",
                           "ConeLimitVariance", "ConeLimitRow", "ConeLimitFluct",
                           "ConeLimitResponse", "ConeLimitFailure", "ConeLimitBound"]),
            ("single", ["RingCharacter", "RingTransform", "RingCommutation",
                        "RingWeight", "RingComparison"]),
            ("green", ["GreenRing", "GreenOrder", "GreenPolynomial", "GreenRatio", "GreenCheck"]),
            ("greenlimit", ["GreenLimitReal", "GreenLimitRows", "GreenLimitSource",
                            "GreenLimitKernel", "GreenLimitFibers", "GreenLimitTrial",
                            "GreenLimitMetric", "GreenLimitSize", "GreenLimitApprox",
                            "GreenLimitSeparate", "GreenLimitFinal"]),
            ("survival", ["SurvivalMass", "SurvivalWalk", "SurvivalState"]),
            ("greenrows", ["GreenRowsSeries", "GreenRowsWalk", "GreenRowsLabels",
                           "GreenRowsCompare", "GreenRowsLimit"]),
        ):
            dep = ROOT / "extensions" / folder
            for name in names:
                run("-R", str(dep), "-o", Path(work) / (name + ".olean"), dep / (name + ".lean"))
        for name in MODULES:
            print("Checking", name, flush=True)
            run("-R", str(HERE), "-o", Path(work) / (name + ".olean"), HERE / (name + ".lean"))
        source = HERE / "RowsLimitAudit.lean"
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
