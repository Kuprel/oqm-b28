#!/usr/bin/env python3
"""Rebuild all the tables from the rational parameters and comparison weights."""
import sys
from pathlib import Path
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from extensions.band import rebuild as band  # noqa: E402
from extensions.depth.rebuild import costs  # noqa: E402
from extensions.peak import settings  # noqa: E402


def gate_costs(cfg):
    nu, delta, c12, scale = cfg.GATE
    noise = (nu, delta, 10*nu + 2*c12, scale)
    return lambda _ordinary, j, wl, wr: costs(noise, j, wl, wr)


def check(cfg, folder):
    with patch.object(band.credit, "costs", gate_costs(cfg)):
        band.check(cfg, folder)


if __name__ == "__main__":
    check(settings, HERE)
