#!/usr/bin/env python3
"""Run the variational proof and the exact integer checks."""
import os
import sys
from argparse import ArgumentParser
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT))
from extensions.count.check import configure  # noqa: E402
from extensions.trial import data  # noqa: E402


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=ROOT / ".lake/trial")
    parser.add_argument("--resume", action="store_true")
    args = parser.parse_args()
    os.environ["LEAN_NAT_MAX_SIZE"] = "268435456"
    build = configure(args.out.resolve(), 1, args.resume)
    for name in ("TrialLine", "TrialTransfer", "TrialPacked", "TrialInk", "TrialSound"):
        build.copy(HERE / (name+".lean"))
    trial = data.read(HERE / "trial.json.gz")
    text = data.HEADER + data.witness(trial, "TrialWitness")
    (build.out / "TrialWitness.lean").write_text(text)
    build.module("TrialWitness")
    build.copy(HERE / "TrialBound.lean", again=True)
    build.run()
    (build.out / "modules.txt").write_text("".join(k+"\n" for k in build.jobs))


if __name__ == "__main__":
    main()
