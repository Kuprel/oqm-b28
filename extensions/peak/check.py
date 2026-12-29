#!/usr/bin/env python3
"""Check the full interval after building extensions/arc."""
import os
import re
import sys
from argparse import ArgumentParser
from pathlib import Path
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT))
from extensions.front import check as front, data  # noqa: E402
from extensions.peak import settings  # noqa: E402

band = front.band
depth = band.depth


class GateWriter(depth.Writer):
    """The effective flip weight changes the entrywise comparison in a single file."""
    def write(self, name, imports, body, *extra):
        if name.endswith("Ends1"):
            body = body.replace(".gn ", ".sn ").replace(".gd ", ".sd ")
            imports = ["GateRaw", *imports]
        if name.endswith("Good"):
            body = band.prior.replace(body, ".Good where",
                ".GateGood where\n  den := by decide +kernel\n  split := by decide +kernel")
        super().write(name, imports, body, *extra)


def gates(text):
    """Use the squared-count constants throughout the doubling and tail estimates."""
    return re.sub(r"\b(CQ|nuq|dnu|c12|cQ|innerCost)(0?)\b", r"g\1\2", text)


class TableWriter(band.credit.Writer):
    def write(self, name, imports, body, *extra):
        if name.endswith("Tables"):
            body = gates(body).replace("gdnu, gcQ, gc12", "gdnu, ginnerCost, gcQ, gc12")
        super().write(name, imports, body, *extra)


def library(build, cfg, folder):
    """Keep the separate noise hypotheses and the first comparison in readable Lean."""
    write = band.prior.write_module

    def adapt(b, name, text):
        if name in (cfg.NAME+"Held", cfg.NAME+"Pairs"):
            b.copy(folder / (name+".lean"))
            return
        if name == cfg.NAME+"Final":
            text = gates(text).replace("HN.nC", "HN.gate.nC")
        write(b, name, text)

    with patch.object(band.credit, "Writer", TableWriter), patch.object(band.prior, "write_module", adapt):
        front.library(build, cfg, folder)


def matrices(build, names, folder):
    for name in names:
        if name.startswith("W"):
            data.node(build, name, folder)
        else:
            writer = GateWriter if name.startswith("G") else depth.Writer
            with patch.object(depth, "HERE", folder), patch.object(depth, "Writer", writer):
                depth.node(build, name)
        # The kernel checks the packed matrix rows. Their bit widths can
        # exceed the default threshold when Lean compares two row types.
        good = build.out / (name+"Good.lean")
        source = good.read_text()
        pos = re.search(r"^(?!import )\S", source, re.M).start()
        good.write_text(source[:pos]+"set_option exponentiation.threshold 32768\n"+source[pos:])


def configure(names, output, description):
    parser = ArgumentParser(description=description)
    parser.add_argument("--jobs", type=int, default=2)
    for name in names:
        parser.add_argument("--"+name, type=Path, default=ROOT / ".lake" / name)
    parser.add_argument("--out", type=Path, default=ROOT / ".lake" / output)
    parser.add_argument("--resume", action="store_true")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("Use a positive job count.")
    previous = [getattr(args, name).resolve() / "out" for name in names]
    previous.append(ROOT / ".lake/theorem1/out")
    for folder, name in zip(previous, (*names, "theorem1"), strict=True):
        module = {"count": "CountRows", "theorem1": "RootLimit"}.get(name, name.capitalize()+"Bracket")
        if not (folder / (module+".olean")).is_file():
            parser.error(f"Build {module} first. Expected it in {folder}.")
    os.environ["LEAN_PATH"] = os.pathsep.join([*map(str, previous), os.environ["LEAN_PATH"]])
    return band.prior.configure(args.out.resolve(), args.jobs, args.resume), previous


def main():
    names = ("arc", "front", "band", "credit", "lift", "depth", "count")
    build, previous = configure(names, "peak", __doc__)
    for name in ("GateNoise", "GateSmall", "GateRaw", "GateCount", "GateLayout", "GateMix"):
        build.copy(HERE / (name+".lean"))
    matrices(build, ("G084", "G090", "N090", "N090Plus", "W084Plus", "W090"), HERE)
    library(build, settings, HERE)
    for name in ("PeakNode", "PeakMix", "PeakExtra", "PeakNodes", "PeakBracket"):
        build.copy(HERE / (name+".lean"), again=name == "PeakBracket")
    band.run(build, previous)


if __name__ == "__main__":
    main()
