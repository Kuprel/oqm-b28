#!/usr/bin/env python3
"""Check the interval with local variation costs after building extensions/field."""
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from extensions.peak import check as peak  # noqa: E402
from extensions.field import windows  # noqa: E402
from extensions.localized import sides  # noqa: E402


def endpoints():
    names = ("field", "peak", "arc", "front", "band", "credit", "lift", "depth", "count")
    build, previous = peak.configure(names, "localized", __doc__)
    for suffix in ("Slope", "Noise", "Curve", "Decide", "Table", "Grid", "Cost",
                   "Charge", "Gate", "Level", "Move"):
        build.copy(HERE / ("Zone"+suffix+".lean"))
    windows.node(build, "B094", HERE)
    peak.matrices(build, ("G094", "N094"), HERE)
    return build, previous


def main():
    from extensions.localized import settings

    build, previous = endpoints()
    peak.matrices(build, ("W094",), HERE)
    sides.library(build, settings, HERE)
    for name in ("LocalizedNode", "LocalizedMix", "LocalizedExtra", "LocalizedNodes", "LocalizedBracket"):
        build.copy(HERE / (name+".lean"), again=name == "LocalizedBracket")
    peak.band.run(build, previous)


if __name__ == "__main__":
    main()
