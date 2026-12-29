#!/usr/bin/env python3
"""Check the longer finite estimates after extensions/finite."""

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
    for name in ("count", "depth", "lift", "finite"):
        parser.add_argument("--" + name, type=Path, default=ROOT / ".lake" / name)
    parser.add_argument("--out", type=Path, default=ROOT / ".lake" / "long")
    parser.add_argument("--resume", action="store_true")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("at least one job is required")
    inputs = []
    paths = []
    for name in ("finite", "lift", "depth", "count"):
        path = getattr(args, name).resolve() / "out"
        module = path / ({"count": "CountRows.olean", "finite": "Finite047.olean"}
                         .get(name, name.capitalize() + "Bracket.olean"))
        if not module.is_file():
            raise SystemExit(f"Missing {module}. Build extensions/{name} first.")
        paths.append(str(path))
        inputs.append(module)
    os.environ["LEAN_PATH"] = os.pathsep.join([*paths, os.environ["LEAN_PATH"]])
    build = depth.prior.configure(args.out.resolve(), args.jobs, args.resume)
    with patch.object(depth, "HERE", HERE):
        depth.node(build, "W120K128")
    build.copy(HERE / "Long047.lean", again=True)
    build.jobs["Long047"].inputs.extend(inputs)
    build.run()
    (build.out / "modules.txt").write_text("".join(k + "\n" for k in build.jobs))


if __name__ == "__main__":
    main()
