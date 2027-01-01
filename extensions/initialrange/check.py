"""Rebuild, audit and kernel replay the modules for a growing range of strict comparisons."""

import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = Path.cwd()
BASE = ("RingCharacter", "RingTransform", "RingCommutation", "RingWeight", "RingComparison")

SURVIVAL = ('SurvivalMass', 'SurvivalWalk', 'SurvivalState', 'SurvivalBounds', 'SurvivalCount', 'SurvivalOrder', 'SurvivalLimit', 'SurvivalWindow', 'SurvivalThreshold', 'SurvivalCrossing')

RETURNS = ('ReturnVacuum', 'ReturnKernel', 'ReturnExchange', 'ReturnBalance', 'ReturnCounts', 'ReturnInitial', 'ReturnGrowth', 'ReturnSlope', 'ReturnPositive', 'ReturnStrict')

ENDPOINT = ('EndpointPair', 'EndpointSupport', 'EndpointOrder', 'EndpointStep', 'EndpointEnvelope', 'EndpointDensity', 'EndpointSingle', 'EndpointTest')

FORWARD = ('ForwardScale', 'ForwardEven', 'ForwardHistory', 'ForwardExpand', 'ForwardMove', 'ForwardIdle', 'ForwardTop', 'ForwardStart', 'ForwardGain', 'ForwardFour', 'ForwardFive', 'ForwardConclusion')


WALKGAP = ('WalkGapSpan', 'WalkGapVacua', 'WalkGapEnergy', 'WalkGapRows', 'WalkGapCost', 'WalkGapVolume', 'WalkGapIterate', 'WalkGapMoment', 'WalkGapBound')


TERMINAL = ('TerminalCounts', 'TerminalTurn', 'TerminalWeights', 'TerminalLower', 'TerminalTangent', 'TerminalUpper', 'TerminalEstimate', 'TerminalTwelfth', 'TerminalMiddle')
MODULES = ('InitialRangePascal', 'InitialRangeRatio', 'InitialRangeSource', 'InitialRangeLoss', 'InitialRangeStay', 'InitialRangeGain', 'InitialRangeStrict', 'InitialRangeMiddle')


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

        groups = (("single", BASE), ("survival", SURVIVAL), ("returns", RETURNS), ("endpoint", ENDPOINT), ("forward", FORWARD), ("walkgap", WALKGAP), ("terminal", TERMINAL), (None, MODULES))
        for folder, modules in groups:
            source = ROOT / "extensions" / folder if folder else HERE
            for name in modules:
                print("Checking", name, flush=True)
                run("-R", str(source), "-o", Path(work) / (name + ".olean"), source / (name + ".lean"))
        source = HERE / "InitialRangeAudit.lean"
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
        for name in BASE + SURVIVAL + RETURNS + ENDPOINT + FORWARD + WALKGAP + TERMINAL + MODULES:
            replay = run("--run", ROOT / "checks" / "Replay.lean", "--module", name)
            result = re.search(r"Verified (\d+) declaration types", replay)
            if not result or f"Kernel replay of {name} complete." not in replay:
                raise SystemExit(f"Missing replay result for {name}")
            count += int(result[1])
        print("Replayed", count, "declarations across", len(BASE + SURVIVAL + RETURNS + ENDPOINT + FORWARD + WALKGAP + TERMINAL + MODULES), "modules.")


if __name__ == "__main__":
    main()
