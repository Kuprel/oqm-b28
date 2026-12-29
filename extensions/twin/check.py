#!/usr/bin/env python3
"""Check the interval with a two-spin correction after building extensions/localized."""
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from extensions.peak import check as peak  # noqa: E402
from extensions.localized import sides  # noqa: E402
from extensions.twin import dualdata, settings, sweepdata  # noqa: E402


def endpoints(build, folder):
    for suffix in ("Window", "Ramp", "Sum", "Hard", "Pad", "Small", "Mix", "Bottom",
                   "Raw", "Node", "Lift", "Pairs"):
        build.copy(folder / ("Sweep"+suffix+".lean"))
    for suffix in ("Local", "Window", "Reward", "Cut", "Mask", "Sum", "Charge", "Noise",
                   "Interpolate", "Pay", "Read", "Ledger", "Small", "Raw", "Split", "Pair", "Block"):
        build.copy(folder / ("Dual"+suffix+".lean"))
    peak.matrices(build, ("G096", "N096"), folder)
    for name in ("Y096", "Y094"):
        dualdata.node(build, name, folder)
    sweepdata.node(build, "W096", folder)


def library(build, cfg, folder):
    """The first cut uses identical weights in the cut and the corrected noise term."""
    sides.library(build, cfg, folder)
    path = build.out / (cfg.NAME+"Tables.lean")
    marker = "(Depth.Tables.all_counts (P := fun i => (cfg).rowOK"
    text = path.read_text()
    if text.count(marker) != 1:
        raise ValueError("missing first cut")
    path.write_text(text.replace(marker, "rfl "+marker))
    for suffix in ("Node", "Mix", "Extra", "Nodes", "Bracket"):
        build.copy(folder / (cfg.NAME+suffix+".lean"), again=suffix == "Bracket")


def main():
    names = ("localized", "field", "peak", "arc", "front", "band", "credit", "lift", "depth", "count")
    build, previous = peak.configure(names, "twin", __doc__)
    endpoints(build, HERE)
    library(build, settings, HERE)
    peak.band.run(build, previous)


if __name__ == "__main__":
    main()
