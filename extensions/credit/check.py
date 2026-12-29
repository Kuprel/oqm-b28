#!/usr/bin/env python3
"""Build the corrected cut proof after the lift proof with Lean 4.38."""
import os
import sys
from argparse import ArgumentParser
from pathlib import Path
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT))
from extensions.depth import check as depth  # noqa: E402
from extensions.credit import layout, settings as cfg  # noqa: E402
from theorem1 import imports  # noqa: E402

prior = depth.prior


class Writer(depth.Writer):
    def write(self, name, imports, body, *extra):
        if name.endswith("TableConstants"):
            data = prior.read(cfg.TABLE)
            body += "".join(prior.tables.select("row"+k, data[k]) for k in "GTR")
        if name.endswith("Tables"):
            body = prior.replace(body, "rfl rfl rfl rfl hs", "rfl rfl rfl rfl rfl rfl rfl hs")
        body = body.replace("cfg.rowOK", "(cfg).rowOK").replace("(all_counts ", "(Depth.Tables.all_counts ")
        super().write(name, imports, body, *extra)


def library(build):
    def read(name):
        folder = prior.HERE if name == "N066" else HERE
        return prior.certificates.read(name, folder)

    write = prior.write_module

    def adapt(b, name, src):
        if name in ("CreditSettings", "CreditPairs"):
            b.copy(HERE / (name + ".lean"))
        elif name == "CreditHeld":
            write(b, name, layout.held(src, cfg))
        elif name == "CreditRange":
            write(b, name, layout.constants(src))
        else:
            write(b, name, depth.layout.adapt(name, src))

    for name in ("Cut", "Noise", "Touch", "Block", "Weights", "Split", "Rows"):
        build.copy(HERE / f"Credit{name}.lean")
    with patch.object(prior, "read", read), patch.object(prior, "reach", cfg):
        writer = Writer(build.out)
        prior.table_files(writer, cfg)
        build.module("CreditTableConstants")
        with patch.object(prior, "write_module", adapt), patch.object(prior.generate, "spec", lambda _: ""):
            with patch.object(prior.generate, "pairs", lambda _: ""):
                prior.library(build, cfg)
        for name in writer.names:
            if name != "CreditTableConstants":
                build.module(name)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=4)
    for name in ("count", "depth", "lift", "out"):
        parser.add_argument("--"+name, type=Path, default=ROOT / ".lake" / ("credit" if name == "out" else name))
    parser.add_argument("--resume", action="store_true")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("at least one job is required")
    previous = [path.resolve() / "out" for path in (args.lift, args.depth, args.count, ROOT / ".lake/theorem1")]
    for path, module in zip(previous, ("LiftBracket", "DepthBracket", "CountRows", "RootLimit")):
        if not (path / (module+".olean")).is_file():
            parser.error(f"Build {module} first. Expected it in {path}.")
    os.environ["LEAN_PATH"] = os.pathsep.join([*map(str, previous), os.environ["LEAN_PATH"]])
    build = prior.configure(args.out.resolve(), args.jobs, args.resume)
    with patch.object(depth, "HERE", HERE):
        for name in ("N078Plus", "N078", "W078"):
            depth.node(build, name)
    library(build)
    for name in ("CreditNode", "CreditNodes", "CreditBracket"):
        build.copy(HERE / (name + ".lean"), again=name == "CreditBracket")
    for name, job in build.jobs.items():
        for used in imports(build.out / (name+".lean")):
            for folder in previous:
                obj = folder / (used+".olean")
                if obj.is_file():
                    job.inputs.append(obj)
                    break
    build.run()
    (build.out / "modules.txt").write_text("".join(k + "\n" for k in build.jobs))


if __name__ == "__main__":
    main()
