#!/usr/bin/env python3
"""Check the interpolation proof after extensions/band and extensions/front."""
import os
import sys
from argparse import ArgumentParser
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT))
from extensions.band import check as band  # noqa: E402
from extensions.front import data  # noqa: E402


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=2)
    names = ("front", "band", "credit", "lift", "depth", "count")
    for name in names:
        parser.add_argument("--" + name, type=Path, default=ROOT / ".lake" / name)
    parser.add_argument("--out", type=Path, default=ROOT / ".lake" / "arc")
    parser.add_argument("--resume", action="store_true")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("at least one job is required")
    previous = [getattr(args, name).resolve() / "out" for name in names]
    previous.append(ROOT / ".lake/theorem1/out")
    for folder, name in zip(previous, (*names, "theorem1"), strict=True):
        module = {"count": "CountRows", "theorem1": "RootLimit"}.get(name, name.capitalize()+"Bracket")
        if not (folder / (module+".olean")).is_file():
            parser.error(f"Build {module} first. Expected it in {folder}.")
    os.environ["LEAN_PATH"] = os.pathsep.join([*map(str, previous), os.environ["LEAN_PATH"]])
    build = band.prior.configure(args.out.resolve(), args.jobs, args.resume)
    for name in ("W078Arc", "W080Arc", "W082Arc"):
        data.node(build, name, HERE)
    for name in ("ArcMix", "ArcExtra", "ArcNoise", "ArcEnergy", "ArcBracket"):
        build.copy(HERE / (name+".lean"), again=name == "ArcBracket")
    band.run(build, previous)


if __name__ == "__main__":
    main()
