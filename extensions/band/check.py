#!/usr/bin/env python3
"""Check the interval proof with Lean after completing the credit proof."""
import os
import sys
from argparse import ArgumentParser
from pathlib import Path
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT))
from extensions.credit import check as credit  # noqa: E402
from extensions.band import settings  # noqa: E402
from theorem1 import imports  # noqa: E402

depth, prior = credit.depth, credit.prior


def library(build, cfg, folder):
    """Specialize the count and credit proofs with the new constants."""
    def read(name):
        source = prior.HERE if name == "N066" else folder
        return prior.certificates.read(name, source)

    write = prior.write_module
    prefix = cfg.NAME

    def adapt(b, name, src):
        if name in (prefix+"Settings", prefix+"Pairs"):
            text = (credit.HERE / ("Credit"+name[len(prefix):]+".lean")).read_text()
            text = text.replace("Count.Credit", "Count."+prefix)
            for key in ("Range", "Held", "TableConstants"):
                text = text.replace("import Credit"+key, "import "+prefix+key)
        elif name == prefix+"Held":
            text = credit.layout.held(src, cfg)
        elif name == prefix+"Range":
            text = credit.layout.constants(src).replace("Credit", prefix)
        else:
            text = depth.layout.adapt(name, src)
        write(b, name, text)

    with patch.object(prior, "read", read), patch.object(prior, "reach", cfg), patch.object(credit, "cfg", cfg):
        writer = credit.Writer(build.out)
        prior.table_files(writer, cfg)
        build.module(prefix+"TableConstants")
        with patch.object(prior, "write_module", adapt), patch.object(prior.generate, "spec", lambda _: ""):
            with patch.object(prior.generate, "pairs", lambda _: ""):
                prior.library(build, cfg)
        for name in writer.names:
            if name != prefix+"TableConstants":
                build.module(name)


def configure(cfg, description):
    parser = ArgumentParser(description=description)
    parser.add_argument("--jobs", type=int, default=4)
    for name in ("count", "depth", "lift", "credit", "out"):
        parser.add_argument("--"+name, type=Path, default=ROOT / ".lake" / (cfg.TABLE if name == "out" else name))
    parser.add_argument("--resume", action="store_true")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("at least one job is required")
    previous = [path.resolve() / "out" for path in
                (args.credit, args.lift, args.depth, args.count, ROOT / ".lake/theorem1")]
    for path, module in zip(previous, ("CreditBracket", "LiftBracket", "DepthBracket", "CountRows", "RootLimit")):
        if not (path / (module+".olean")).is_file():
            parser.error(f"Build {module} first. Expected it in {path}.")
    os.environ["LEAN_PATH"] = os.pathsep.join([*map(str, previous), os.environ["LEAN_PATH"]])
    return prior.configure(args.out.resolve(), args.jobs, args.resume), previous


def run(build, previous):
    for name, job in build.jobs.items():
        for used in imports(build.out / (name+".lean")):
            for folder in previous:
                obj = folder / (used+".olean")
                if obj.is_file():
                    job.inputs.append(obj)
                    break
    build.run()
    (build.out / "modules.txt").write_text("".join(k + "\n" for k in build.jobs))


def main():
    build, previous = configure(settings, __doc__)
    with patch.object(depth, "HERE", HERE):
        for name in ("N071Plus", "W074", "W071"):
            depth.node(build, name)
    library(build, settings, HERE)
    for name in ("BandMix", "BandExtra", "BandNodes", "BandBracket"):
        build.copy(HERE / (name+".lean"), again=name == "BandBracket")
    run(build, previous)


if __name__ == "__main__":
    main()
