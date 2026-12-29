#!/usr/bin/env python3
"""Verify the envelope after extensions/trial and extensions/band."""
import os
import sys
from argparse import ArgumentParser
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT))
from extensions.band import check as band  # noqa: E402
from extensions.trial import data  # noqa: E402


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=2)
    names = ("trial", "band", "credit", "lift", "depth", "count")
    for name in names:
        parser.add_argument("--" + name, type=Path, default=ROOT / ".lake" / name)
    parser.add_argument("--out", type=Path, default=ROOT / ".lake" / "envelope")
    parser.add_argument("--resume", action="store_true")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("at least one job is required")
    previous = [getattr(args, name).resolve() / "out" for name in names]
    previous.append(ROOT / ".lake/theorem1/out")
    for folder, name in zip(previous, (*names, "theorem1"), strict=True):
        module = {"trial": "TrialSound", "count": "CountRows", "theorem1": "RootLimit"}.get(
            name, name.capitalize()+"Bracket")
        if not (folder / (module+".olean")).is_file():
            parser.error(f"Build {module} first. Expected it in {folder}.")
    os.environ["LEAN_PATH"] = os.pathsep.join([*map(str, previous), os.environ["LEAN_PATH"]])
    os.environ["LEAN_NAT_MAX_SIZE"] = "268435456"
    build = band.prior.configure(args.out.resolve(), args.jobs, args.resume)
    build.copy(HERE / "Envelope.lean")
    for path in sorted(HERE.glob("V*.json.gz")):
        name = path.name.split(".")[0]
        text = data.HEADER + data.witness(data.read(path), name)
        (build.out / (name+".lean")).write_text(text)
        build.module(name)
    build.copy(HERE / "EnvelopeBound.lean", again=True)
    band.run(build, previous)


if __name__ == "__main__":
    main()
