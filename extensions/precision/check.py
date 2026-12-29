#!/usr/bin/env python3
"""Check the two parity sectors in separate ranges of columns."""
import os
import sys
from argparse import ArgumentParser
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT))
from extensions.count.check import configure  # noqa: E402
from extensions.trial.data import read  # noqa: E402
from columns import generate  # noqa: E402


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=ROOT / ".lake/precision")
    parser.add_argument("--resume", action="store_true")
    parser.add_argument("--trial", type=Path, default=ROOT / ".lake/trial")
    parser.add_argument("--jobs", type=int, default=1, help="RAM-intensive, use one by default")
    parser.add_argument("--width", type=int, default=12)
    args = parser.parse_args()
    if args.width < 1:
        parser.error("the width must be positive")
    os.environ["LEAN_NAT_MAX_SIZE"] = "268435456"
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    trial_out = args.trial.resolve() / "out"
    sound = trial_out / "TrialSound.olean"
    if not sound.is_file():
        parser.error(f"Build extensions/trial first. Expected {sound}.")
    os.environ["LEAN_PATH"] = str(trial_out) + os.pathsep + os.environ.get("LEAN_PATH", "")
    build = configure(args.out.resolve(), args.jobs, args.resume)
    build.copy(HERE / "TrialSlice.lean")
    build.jobs["TrialSlice"].inputs.append(sound)
    trial = read(HERE / "precision.json.gz")
    for name, text in generate(trial, args.width):
        (build.out / (name+".lean")).write_text(text)
        build.module(name)
    build.copy(HERE / "PrecisionBound.lean", again=True)
    build.run()
    (build.out / "modules.txt").write_text("".join(k+"\n" for k in build.jobs))


if __name__ == "__main__":
    main()
