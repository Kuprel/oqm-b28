#!/usr/bin/env python3
"""Check the extension after the depth build with the project's Lean toolchain."""

import os
import sys
from argparse import ArgumentParser
from pathlib import Path
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT))
from extensions.depth import check as depth  # noqa: E402
from extensions.lift import settings as cfg  # noqa: E402
from theorem1 import imports  # noqa: E402

prior = depth.prior


class Writer(depth.Writer):
    def write(self, name, imports, body, *extra):
        if name.endswith("TableConstants"):
            data = prior.read(cfg.TABLE)
            body += "".join(prior.tables.select("row"+k, data[k]) for k in "GR")
        # LiftSpec already accounts for the right grid inside its row test.
        body = body.replace("cfg.rowOK", "(cfg).rowOK").replace("(all_counts ", "(Depth.Tables.all_counts ")
        super().write(name, imports, body, *extra)


def library(build):
    def read(name):
        directory = prior.HERE if name == "N066" else HERE
        return prior.certificates.read(name, directory)

    write = prior.write_module

    def adapt(b, name, src):
        if name in ("LiftSettings", "LiftPairs"):
            b.copy(HERE / (name + ".lean"))
        else:
            write(b, name, depth.layout.adapt(name, src))

    build.copy(HERE / "LiftBase.lean")
    build.copy(HERE / "LiftCut.lean")
    build.copy(HERE / "LiftRows.lean")
    with patch.object(prior, "read", read), patch.object(prior, "reach", cfg):
        writer = Writer(build.out)
        prior.table_files(writer, cfg)
        build.module("LiftTableConstants")
        # The two files kept here replace the earlier ramp and its application.
        with patch.object(prior, "write_module", adapt), patch.object(prior.generate, "spec", lambda _: ""):
            with patch.object(prior.generate, "pairs", lambda _: ""):
                prior.library(build, cfg)
        for name in writer.names:
            if name != "LiftTableConstants":
                build.module(name)
    source = (depth.HERE / "DepthInterpolate.lean").read_text()
    write(build, "LiftInterpolate", source.replace("Depth", "Lift"))
    for name in ("LiftNodes", "LiftFinite", "LiftInterval", "LiftWindow", "LiftBracket"):
        build.copy(HERE / f"{name}.lean", again=name in ("LiftBracket", "LiftWindow", "LiftInterval"))


def configure(out, jobs, resume, previous):
    base = ROOT / ".lake" / "theorem1" / "out"
    for name in ("DepthBracket", "DepthSettings", "DepthLevel", "DepthCut", "RightGrid",
                 "W070Good", "W072Good", "N070Good", "N072Good"):
        if not (previous / (name+".olean")).is_file():
            raise SystemExit(f"Missing {name}. Build extensions/depth first.")
    os.environ["LEAN_PATH"] = os.pathsep.join([str(previous), str(base), os.environ["LEAN_PATH"]])
    build = prior.configure(out, jobs, resume)
    library(build)
    for name, job in build.jobs.items():
        for used in imports(out / (name+".lean")):
            obj = previous / (used+".olean")
            if obj.is_file():
                job.inputs.append(obj)
    return build


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--out", type=Path, default=ROOT / ".lake" / "lift")
    parser.add_argument("--depth", type=Path, default=ROOT / ".lake" / "depth")
    parser.add_argument("--count", type=Path, default=ROOT / ".lake" / "count")
    parser.add_argument("--resume", action="store_true")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("at least one job is required")
    count = args.count.resolve() / "out"
    if not (count / "CountRows.olean").is_file():
        raise SystemExit("Build extensions/count before running this check.")
    os.environ["LEAN_PATH"] = str(count) + os.pathsep + os.environ["LEAN_PATH"]
    build = configure(args.out.resolve(), args.jobs, args.resume, args.depth.resolve() / "out")
    build.run()
    (build.out / "modules.txt").write_text("".join(k + "\n" for k in build.jobs))


if __name__ == "__main__":
    main()
