#!/usr/bin/env python3
"""Check the interval from 12/125 to 49/500 using integer arithmetic."""
import sys
from fractions import Fraction as F
from pathlib import Path
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from extensions.twin import verify as twin  # noqa: E402
from extensions.depth.verify import require  # noqa: E402
from extensions.interval98 import settings  # noqa: E402


def node(label):
    folder = twin.HERE if label in {"Y096", "N096", "W096"} else HERE
    if label.startswith("W"):
        return twin.energy.energy(label, folder=folder)
    if label.startswith("Y"):
        return twin.operators.noise(label, folder=folder)
    with patch.object(twin.peak, "HERE", folder):
        return twin.peak.node(label)


if __name__ == "__main__":
    require(settings.TOP == F(49, 500), "wrong upper endpoint")
    with patch.object(twin.depth.scales, "check_tables", twin.localized.check_tables):
        twin.verify(("W098", "N098", "Y098", "G098", "W096", "N096", "Y096", "G096Wide"),
                    node, settings, HERE, F(12, 125))
