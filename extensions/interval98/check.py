#!/usr/bin/env python3
"""Verify the interval [12/125, 49/500] after building extensions/twin."""
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from extensions.peak import check as peak  # noqa: E402
from extensions.twin import check as twin  # noqa: E402
from extensions.interval98 import settings  # noqa: E402


def main():
    names = ("twin", "localized", "field", "peak", "arc", "front", "band", "credit", "lift", "depth", "count")
    build, previous = peak.configure(names, "interval98", __doc__)
    peak.matrices(build, ("G098", "G096Wide", "N098"), HERE)
    twin.dualdata.node(build, "Y098", HERE)
    twin.sweepdata.node(build, "W098", HERE)
    twin.library(build, settings, HERE)
    peak.band.run(build, previous)


if __name__ == "__main__":
    main()
