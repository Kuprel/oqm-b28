#!/usr/bin/env python3
"""Check the finite estimates after the all-length proof in extensions/lift."""

import os
import sys
from argparse import ArgumentParser
from pathlib import Path
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT))
from extensions.depth import check as depth  # noqa: E402


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=3)
    for name in ("count", "depth", "lift"):
        parser.add_argument("--" + name, type=Path, default=ROOT / ".lake" / name)
    parser.add_argument("--out", type=Path, default=ROOT / ".lake" / "finite")
    parser.add_argument("--resume", action="store_true")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("at least one job is required")
    inputs = []
    paths = []
    for name in ("lift", "depth", "count"):
        path = getattr(args, name).resolve() / "out"
        module = path / (name.capitalize() + "Bracket.olean" if name != "count" else "CountRows.olean")
        if not module.is_file():
            raise SystemExit(f"Missing {module}. Build extensions/{name} first.")
        paths.append(str(path))
        inputs.append(module)
    os.environ["LEAN_PATH"] = os.pathsep.join([*paths, os.environ["LEAN_PATH"]])
    build = depth.prior.configure(args.out.resolve(), args.jobs, args.resume)
    with patch.object(depth, "HERE", HERE):
        for name in ("W110", "W120"):
            depth.node(build, name)
    build.copy(HERE / "Finite047.lean", again=True)
    build.jobs["Finite047"].inputs.extend(inputs)
    build.run()
    (build.out / "modules.txt").write_text("".join(k + "\n" for k in build.jobs))


if __name__ == "__main__":
    main()
