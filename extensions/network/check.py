"""Rebuild, audit and kernel replay the modules for packed comparisons at ten and eleven bits."""

import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = Path.cwd()
GROUPS = (
    ('neighborhood', (
        'CutPin',
    )),
    ('splice', (
        'SpliceArm', 'SpliceEigen', 'SpliceTwin',
        'SpliceProduct', 'SpliceCross', 'SpliceBound',
        'SpliceCriterion', 'SpliceRate', 'SpliceSignal',
        'SpliceInterval',
    )),
    ('localize', (
        'CutDirection',
    )),
    ('conetest', (
        'ConeTestCompare', 'ConeTestProduct', 'ConeTestColumns',
        'ConeTestRun',
    )),
    ('lane', (
        'LaneDigits', 'LanePack', 'LaneLinearity',
        'LaneBounds', 'LaneDiagonal', 'LaneProduct',
        'LaneCheck',
    )),
)
BASE = tuple(m for _, mods in GROUPS for m in mods)
MODULES = ('LaneStripes', 'LaneTurn', 'LaneFlags', 'LaneCompare', 'LaneNetwork', 'LaneRead', 'LaneBinary10', 'LaneNetwork10B', 'LaneBinary11', 'LaneNetwork11B', 'LaneLarger')


INPUTS = {
    "rows10.bin": "ecc7b4623045456207115294be30a66cbd078ad5015347b8c9b212cfeeb872a0",
    "rows11.bin": "913b883012e3a682e848a6e6be3c982007996982ad8453b72b1ed8a1456f8aa3",
}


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
    for name, digest in INPUTS.items():
        if hashlib.sha256((HERE / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Changed certificate data in {name}")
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
        source = HERE / "LaneAudit.lean"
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
