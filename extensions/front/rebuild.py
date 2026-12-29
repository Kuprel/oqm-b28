#!/usr/bin/env python3
"""Recompute all table entries from the endpoint weights and twenty choices."""
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from extensions.band.rebuild import check  # noqa: E402
from extensions.front import settings  # noqa: E402


if __name__ == "__main__":
    check(settings, HERE)
