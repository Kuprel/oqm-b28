"""Build and replay the packed cone certificate at six sites."""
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
    'ProductClosure', 'RayCube', 'RayBlend', 'DigitCode',
    'DigitBounds', 'DigitBlend', 'DigitPack', 'DigitSign',
    'DigitGram', 'DigitCheck', 'DigitData', 'DigitStart',
    'DigitPart000', 'DigitPart100', 'DigitPart200', 'DigitPart300',
    'DigitPart400', 'DigitPart500', 'DigitPart600', 'DigitPart700',
    'DigitFinish',
]
STATEMENTS = [
    'scale_pos', 'scale_step', 'code_eq', 'code_step',
    'code_bound', 'code_zero', 'dot_bound', 'image_bound',
    'pair_bound', 'blend_bound', 'diff_bound', 'code_blend',
    'compact_true', 'pk_lt', 'dig_eq', 'dig_pk',
    'unpack', 'broadcast_eq', 'dig_and', 'checkSmall_true',
    'cast_pk', 'cast_broadcast', 'field_short', 'field_eq',
    'checkSigns_true', 'unpack_short', 'join_eq', 'gram_eq',
    'gram_true', 'testRow_true', 'batch_true', 'Covers.join',
    'certify_cover', 'dim5', 'first5', 'field5',
    'short5', 'smallG5', 'smallA5', 'smallB5',
    'gram5_eq', 'dualA5_eq', 'dualB5_eq', 'test5_true',
    'checked0', 'cover0', 'checked100', 'cover100',
    'checked200', 'cover200', 'checked300', 'cover300',
    'checked400', 'cover400', 'checked500', 'cover500',
    'checked600', 'cover600', 'checked700', 'cover700',
    'certificate5', 'every_word5',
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
        elif key.startswith("Ray"):
            base = ROOT / "extensions/rays"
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
    audit.write_text("import DigitFinish\n\n" +
                     "".join(f"#print axioms {k}\n" for k in keys))
    text = local.runner.launch(["lean", "-j1", str(audit)], ROOT, env, log / "axioms.txt")
    lines = re.sub(r",\n +", ", ", text).strip().splitlines()
    def axioms(k):
        if k.endswith((
                '.scale_step',
        )):
            return "[propext]"
        if k.endswith((
                '.field5',
        )):
            return "[propext, Classical.choice]"
        if k.endswith((
                '.smallG5',
        )):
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
        with tempfile.TemporaryDirectory(prefix="b28-six-") as folder:
            verify(Path(folder))


if __name__ == "__main__":
    main()
