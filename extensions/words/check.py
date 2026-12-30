"""Build and replay the integer product criterion for a single transition."""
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
    'ProductClosure', 'ProductExamples',
]
STATEMENTS = [
    'slope', 'vanish', 'proportional', 'norm_comparison',
    'maximizing_kernel', 'contains', 'ground', 'halfspaces_stable',
    'from_column', 'from_columns', 'form_at', 'form_symm',
    'vacuum', 'comparison', 'overlap', 'identity',
    'ratio', 'slope_bound', 'excludes', 'obstruction',
    'single', 'lift_scale', 'lift_flip', 'lift_charge',
    'lift_point', 'lift_gap', 'lift_step', 'row_zero',
    'row_next', 'row_gt', 'up_vec', 'up_add',
    'up_zero', 'next_column', 'expand', 'lift_entry',
    'test_of_profile', 'unique_root', 'single_of_profiles', 'eventual_witness',
    'step_next', 'left_eq', 'right_eq', 'left_next',
    'right_next', 'left_zero', 'right_zero', 'one_nn',
    'left_nn', 'right_nn', 'row_nn', 'vac_form',
    'left_vac', 'row_edge', 'entry_swap', 'edge',
    'interior_iff', 'test_row', 'test_entry', 'profile_of_words',
    'single_of_words', 'nonneg_on', 'on_word', 'words_of_certificate',
    'single_of_certificates', 'finite_check', 'certificate1', 'certificate2',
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
        base = ROOT / "extensions/localize" if key == "CutDirection" else HERE
        src = base / (key + ".lean")
        cmd = ["lean", "-j1", "-R", str(base), "-o", str(out / (key + ".olean")), str(src)]
        text = local.runner.launch(cmd, ROOT, env, log / (key + ".build"))
        if text.strip():
            raise RuntimeError(f"Unexpected compiler messages for {key}\n{text[:1500]}")
        cmd = ["lean", "-s65536", "--run", "checks/Replay.lean", "--module", key]
        text = local.runner.launch(cmd, ROOT, env, log / (key + ".replay"))
        count += local.check_replay(text, key)
        records.append(text)
    keys = ["Theory.KitaevCut.Products." + k for k in keys]
    audit = work / "Audit.lean"
    audit.write_text("import " + names[-1] + "\n\n" +
                     "".join(f"#print axioms {k}\n" for k in keys))
    text = local.runner.launch(["lean", "-j1", str(audit)], ROOT, env, log / "axioms.txt")
    lines = re.sub(r",\n +", ", ", text).strip().splitlines()
    def axioms(k):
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
        with tempfile.TemporaryDirectory(prefix="b28-words-") as folder:
            verify(Path(folder))


if __name__ == "__main__":
    main()
