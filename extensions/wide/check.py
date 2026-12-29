#!/usr/bin/env python3
"""Check eight-bit windows after extensions/long."""

import os
import sys
from argparse import ArgumentParser
from pathlib import Path
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT))
from extensions.depth import check as depth  # noqa: E402
from extensions.wide import data  # noqa: E402


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=3)
    for name in ("count", "depth", "lift", "finite", "long"):
        parser.add_argument("--" + name, type=Path, default=ROOT / ".lake" / name)
    parser.add_argument("--out", type=Path, default=ROOT / ".lake" / "wide")
    parser.add_argument("--resume", action="store_true")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("at least one job is required")
    inputs = []
    paths = []
    for name in ("long", "finite", "lift", "depth", "count"):
        path = getattr(args, name).resolve() / "out"
        module = path / ({"long": "Long047.olean", "count": "CountRows.olean", "finite": "Finite047.olean"}
                         .get(name, name.capitalize() + "Bracket.olean"))
        if not module.is_file():
            raise SystemExit(f"Missing {module}. Build extensions/{name} first.")
        paths.append(str(path))
        inputs.append(module)
    os.environ["LEAN_PATH"] = os.pathsep.join([*paths, os.environ["LEAN_PATH"]])
    # Bit-packed checking of a 256 by 256 matrix exceeds the default
    # kernel limit on the size of a natural number.
    os.environ["LEAN_NAT_MAX_SIZE"] = "268435456"
    build = depth.prior.configure(args.out.resolve(), args.jobs, args.resume)
    build.copy(HERE / "Flat.lean")
    build.copy(HERE / "RawH.lean")
    data.node(build, "H122A", HERE)
    with patch.object(depth, "HERE", HERE):
        depth.node(build, "W100K64")
    build.copy(HERE / "Wide047.lean", again=True)
    build.jobs["Wide047"].inputs.extend(inputs)
    build.run()
    (build.out / "modules.txt").write_text("".join(k + "\n" for k in build.jobs))


if __name__ == "__main__":
    main()
