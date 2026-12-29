#!/usr/bin/env python3
"""Check the full interval after building extensions/peak."""
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from extensions.peak import check as peak  # noqa: E402
from extensions.field import windows  # noqa: E402


def ends(build, folder=HERE):
    for suffix in ("Square", "Soft", "Left", "LeftWin", "Right", "Cost", "End",
                   "RightWin", "Noise", "Small", "Layout", "Raw", "Interpolate", "Block"):
        build.copy(folder / ("Field"+suffix+".lean"))


def main():
    from extensions.field import settings

    names = ("peak", "arc", "front", "band", "credit", "lift", "depth", "count")
    build, previous = peak.configure(names, "field", __doc__)
    ends(build)
    for name in ("B090", "B092"):
        windows.node(build, name)
    peak.matrices(build, ("G092", "N092", "W090Final", "W092"), HERE)
    peak.library(build, settings, HERE)
    for name in ("FieldNode", "FieldMix", "FieldExtra", "FieldNodes", "FieldBracket"):
        build.copy(HERE / (name+".lean"), again=name == "FieldBracket")
    peak.band.run(build, previous)


if __name__ == "__main__":
    main()
