#!/usr/bin/env python3
"""Verify the interval [49/500, 1/10] after building extensions/interval98."""
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from extensions.peak import check as peak
from extensions.twin import check as twin
import assembly
import packed


def main():
    names = ("interval98", "twin", "localized", "field", "peak", "arc", "front", "band", "credit", "lift", "depth", "count")
    build, previous = peak.configure(names, "hundred", __doc__)
    peak.matrices(build, ("G100", "N100"), HERE)
    twin.dualdata.node(build, "Y100", HERE)
    twin.sweepdata.node(build, "W100", HERE)
    packed.begin(build)
    for suffix in ("Chunks", "Profile", "Held", "Node", "Mix", "Extra", "Rows", "Pairs", "Top", "Final", "Nodes"):
        build.copy(HERE / ("Hundred"+suffix+".lean"))
    data = packed.read()
    checked = packed.entries(build, data)
    assembly.tables_proof(build, data, checked)
    build.copy(HERE / "HundredBracket.lean", again=True)
    peak.band.run(build, previous)


if __name__ == "__main__":
    main()
