#!/usr/bin/env python3
"""Verify the interval [1/10, 801/8000] after building extensions/hundred."""
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from extensions.peak import check as peak  # noqa: E402
from extensions.twin import check as twin  # noqa: E402


def main():
    names = ("hundred", "interval98", "twin", "localized", "field", "peak", "arc", "front", "band", "credit", "lift", "depth", "count")
    build, previous = peak.configure(names, "balance", __doc__)
    import assembly, packed, widener
    widener.matrices(build, ("G0100", "G0101"), HERE)
    peak.matrices(build, ("N101",), HERE)
    twin.dualdata.node(build, "Y101", HERE)
    twin.sweepdata.node(build, "W101", HERE)
    packed.begin(build)
    for suffix in ("Chunks", "Profile", "Held", "Node", "Mix", "Extra", "Rows", "Pairs", "Top", "Final", "Nodes"):
        build.copy(HERE / ("Balance"+suffix+".lean"))
    data = packed.read()
    checked = packed.entries(build, data)
    assembly.tables_proof(build, data, checked)
    build.copy(HERE / "BalanceBracket.lean", again=True)
    peak.band.run(build, previous)


if __name__ == "__main__":
    main()
