#!/usr/bin/env python3
"""Check the first-root estimates after extensions/nine."""

import os
import sys
from argparse import ArgumentParser
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT))
from extensions.depth import check as depth  # noqa: E402
from extensions.wide import data  # noqa: E402


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=3)
    for name in ("count", "depth", "lift", "finite", "long", "wide", "scale", "credit", "band", "large", "step", "nine"):
        parser.add_argument("--" + name, type=Path, default=ROOT / ".lake" / name)
    parser.add_argument("--out", type=Path, default=ROOT / ".lake" / "cut138")
    parser.add_argument("--resume", action="store_true")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("at least one job is required")
    inputs = []
    paths = []
    for name in ("nine", "large", "step", "band", "credit", "scale", "wide", "long", "finite", "lift", "depth", "count"):
        path = getattr(args, name).resolve() / "out"
        module = path / ({"large": "Large047.olean", "step": "Step047.olean", "nine": "Nine047.olean",
                         "scale": "Scale047.olean", "wide": "Wide047.olean", "long": "Long047.olean", "count": "CountRows.olean", "finite": "Finite047.olean"}
                         .get(name, name.capitalize() + "Bracket.olean"))
        if not module.is_file():
            raise SystemExit(f"Missing {module}. Build extensions/{name} first.")
        paths.append(str(path))
        inputs.append(module)
    os.environ["LEAN_PATH"] = os.pathsep.join([*paths, os.environ["LEAN_PATH"]])
    os.environ["LEAN_NAT_MAX_SIZE"] = "1073741824"
    build = depth.prior.configure(args.out.resolve(), args.jobs, args.resume)
    data.node(build, "H138Tri", HERE)
    build.copy(HERE / "Cut138.lean", again=True)
    build.jobs["Cut138"].inputs.extend(inputs)
    build.run()
    (build.out / "modules.txt").write_text("".join(k + "\n" for k in build.jobs))


if __name__ == "__main__":
    main()
