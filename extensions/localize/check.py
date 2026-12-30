"""Build and replay the localization and uniqueness criteria for positive roots."""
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

MODULES = ['CutDirection', 'CutLocation', 'CutWalsh', 'CutTree', 'CutEnergy', 'CutAngle', 'CutUnique', 'CutRay']
STATEMENTS = [
    'direction_zero', 'direction_succ', 'affine', 'direction_symm',
    'direction_sq', 'direction_norm', 'root_witness', 'kernel',
    'pairing', 'same_root', 'root_quadratic', 'positive',
    'Sweep.fixed', 'slack_dot', 'Enclosure.covers', 'Enclosure.width',
    'single_of_enclosures', 'merged_dual', 'pack_zero', 'vac_cast',
    'merged_row', 'walsh_zero', 'walsh_succ', 'walsh_sweep',
    'walsh_step', 'Flow.balance', 'Flow.diff', 'Flow.path',
    'arc_nonneg', 'Flow.bound', 'weighted_energy', 'arc_bound',
    'Flow.poincare', 'dot_cauchy', 'close_of_projected', 'compare_direction',
    'angle_of_flow', 'Angle.cross', 'Angle.direction_lower', 'Angle.unique',
    'Angle.refine_radius', 'certificate28', 'Ray.unique', 'single_of_rays',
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
        src = HERE / (key + ".lean")
        cmd = ["lean", "-j1", "-R", str(HERE), "-o", str(out / (key + ".olean")), str(src)]
        text = local.runner.launch(cmd, ROOT, env, log / (key + ".build"))
        if text.strip():
            raise RuntimeError(f"Unexpected compiler messages for {key}\n{text[:1500]}")
        cmd = ["lean", "-s65536", "--run", "checks/Replay.lean", "--module", key]
        text = local.runner.launch(cmd, ROOT, env, log / (key + ".replay"))
        count += local.check_replay(text, key)
        records.append(text)
    keys = ["Theory.KitaevCut.Localization." + k for k in keys]
    audit = work / "Audit.lean"
    audit.write_text("import " + names[-1] + "\n\n" +
                     "".join(f"#print axioms {k}\n" for k in keys))
    text = local.runner.launch(["lean", "-j1", str(audit)], ROOT, env, log / "axioms.txt")
    lines = re.sub(r",\n +", ", ", text).strip().splitlines()
    def axioms(k):
        return "[propext, Quot.sound]" if k.endswith(".pack_zero") else local.STANDARD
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
        os.nice(max(0, 19 - os.nice(0)))
    if args.out:
        if args.out.exists():
            ap.error("Choose a fresh output directory")
        verify(args.out.resolve())
    else:
        with tempfile.TemporaryDirectory(prefix="b28-localize-") as folder:
            verify(Path(folder))


if __name__ == "__main__":
    main()
