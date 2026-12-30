"""Build and replay the finite invariant families for matrix products."""
from __future__ import annotations

import argparse
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = Path.cwd()
sys.path.insert(0, str(ROOT / "extensions/neighborhood"))
import check as local

MODULES = [
    'CutDirection', 'ProductMinimum', 'ProductCone', 'ProductOrbit',
    'ProductPair', 'ProductSecant', 'ProductMatrices', 'ProductGrid',
    'ProductCoefficients', 'ProductBlocks', 'ProductEdges', 'ProductWords',
    'ProductClosure', 'RayCube', 'RayBlend', 'RayBits3',
    'RayBits4',
]
STATEMENTS = [
    'every_true', 'total_eq', 'inner_eq', 'action_eq',
    'equal_true', 'all_true', 'blend_coefficients', 'valid_implies',
    'certify', 'first3', 'closed3', 'pairs3',
    'certificate3', 'every_word3', 'first4', 'closed4',
    'pairs4', 'certificate4', 'every_word4',
]


def verify(work):
    log = work / "log"
    out = work / "out"
    out.mkdir(parents=True)
    log.mkdir()
    names = MODULES.copy()
    keys = STATEMENTS.copy()
    env = local.runner.env_for(work)
    print(subprocess.check_output(["lean", "--version"], text=True).strip(), flush=True)
    records = []
    count = 0
    for key in names:
        print(f"Checking {key}", flush=True)
        if key == "CutDirection":
            base = ROOT / "extensions/localize"
        elif key.startswith("Product"):
            base = ROOT / "extensions/words"
        else:
            base = HERE
        src = base / (key + ".lean")
        cmd = ["lean", "-j1", "-R", str(base), "-o", str(out / (key + ".olean")), str(src)]
        text = local.runner.launch(cmd, ROOT, env, log / (key + ".build"))
        if text.strip():
            raise RuntimeError(f"Unexpected compiler messages for {key}\n{text[:1500]}")
        cmd = ["lean", "-s65536", "--run", "checks/Replay.lean", "--module", key]
        text = local.runner.launch(cmd, ROOT, env, log / (key + ".replay"))
        count += local.check_replay(text, key)
        records.append(text)
    keys = ["Theory.KitaevCut.Products.Rays." + k for k in keys]
    audit = work / "Audit.lean"
    audit.write_text("import RayBits3\nimport RayBits4\n\n" +
                     "".join(f"#print axioms {k}\n" for k in keys))
    text = local.runner.launch(["lean", "-j1", str(audit)], ROOT, env, log / "axioms.txt")
    lines = re.sub(r",\n +", ", ", text).strip().splitlines()
    def axioms(k):
        if k.endswith(".every_true"):
            return "[propext]"
        if k.endswith((".all_true", ".pairs3", ".pairs4")):
            return "[propext, Quot.sound]"
        return local.STANDARD
    if lines != [f"'{k}' depends on axioms: {axioms(k)}" for k in keys]:
        raise RuntimeError(f"Unexpected axiom list\n{text}")
    result = (f"Replayed {len(names)} modules and {count} declaration types. "
              f"No skipped entries. Checked {len(keys)} axiom lists.\n")
    (log / "replay.log").write_text("".join(records) + result)
    print(result, end="")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out", type=Path, help="A fresh directory for objects and logs")
    args = ap.parse_args()
    if not (ROOT / "checks/Replay.lean").is_file():
        ap.error("Run from the B28 project root")
    if hasattr(os, "nice"):
        os.nice(max(0, 10 - os.nice(0)))
    if args.out:
        if args.out.exists():
            ap.error("Choose a fresh output directory")
        verify(args.out.resolve())
    else:
        with tempfile.TemporaryDirectory(prefix="b28-rays-") as folder:
            verify(Path(folder))


if __name__ == "__main__":
    main()
