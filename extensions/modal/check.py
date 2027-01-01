"""Rebuild dependencies, audit statements and replay the uniform interval and sample theorems."""

import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = Path.cwd()
GROUPS = (
    ('single', (
        'RingCharacter', 'RingTransform', 'RingCommutation',
        'RingWeight', 'RingComparison',
    )),
    ('survival', (
        'SurvivalMass', 'SurvivalWalk', 'SurvivalState',
        'SurvivalBounds', 'SurvivalCount', 'SurvivalOrder',
        'SurvivalLimit', 'SurvivalWindow', 'SurvivalThreshold',
        'SurvivalCrossing',
    )),
    ('returns', (
        'ReturnVacuum', 'ReturnKernel', 'ReturnExchange',
        'ReturnBalance', 'ReturnCounts', 'ReturnInitial',
        'ReturnGrowth', 'ReturnSlope', 'ReturnPositive',
        'ReturnStrict',
    )),
    ('endpoint', (
        'EndpointPair',
    )),
    ('surface', (
        'SurfaceMove', 'SurfacePad', 'SurfaceEnd',
        'SurfaceCertificate', 'SurfaceWitness', 'SurfaceRing',
    )),
    ('tilt', (
        'TiltIncrement', 'TiltMove', 'TiltSum',
        'TiltBulk', 'TiltMatch', 'TiltEnergy',
        'TiltQuarter', 'TiltLinks', 'TiltAverage',
        'TiltSquare', 'TiltError',
    )),
    ('duo', (
        'DuoSkew', 'DuoReflect', 'DuoFlux',
        'DuoCharge', 'DuoVacuum', 'DuoLift',
        'DuoExchange', 'DuoBalance', 'DuoColors',
        'DuoIdentity', 'DuoDeficit', 'DuoStrict',
        'DuoReverse', 'DuoSum', 'DuoDeriv',
        'DuoRectangle', 'DuoLog', 'DuoEnergy',
        'DuoTest',
    )),
    ('pathgap', (
        'PathGapPeak', 'PathGapTerms', 'PathGapSize',
        'PathGapScore', 'PathGapEnergy',
    )),
    ('central', (
        'CentralExtra', 'CentralCopies', 'CentralBinomial',
        'CentralReverse', 'CentralMass', 'CentralCut',
        'CentralPeak', 'CentralLocation', 'CentralCost',
        'CentralPrescribe', 'CentralSmall', 'CentralIndex',
        'CentralHigh', 'CentralEnergy', 'CentralTest',
    )),
)
GROUPS = GROUPS + (('boxes', ('BoxesSupport', 'BoxesTriangle', 'BoxesCorners', 'BoxesPair', 'BoxesFlip', 'BoxesMerge', 'BoxesSquares', 'BoxesPass', 'BoxesAxis', 'BoxesMass', 'BoxesEnergy', 'BoxesWindow', 'BoxesOrder')),)
GROUPS = GROUPS + (('runs', ('MarkRunMoments', 'MarkRunOrder', 'MarkRunBarrier', 'MarkRunGain', 'MarkRunBlock', 'MarkRunMass', 'MarkRunEnergy', 'MarkRunForce', 'MarkRunMany',)),)
MODULES = ('ModalSupport', 'ModalEnvelope', 'ModalPeak', 'ModalLog', 'ModalLocation', 'ModalPrevious', 'ModalLift', 'ModalBand', 'ModalSample', 'ModalTest',)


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

        groups = GROUPS + ((None, MODULES),)
        for folder, modules in groups:
            source = ROOT / "extensions" / folder if folder else HERE
            for name in modules:
                print("Checking", name, flush=True)
                run("-R", str(source), "-o", Path(work) / (name + ".olean"), source / (name + ".lean"))
        source = HERE / "ModalAudit.lean"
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
