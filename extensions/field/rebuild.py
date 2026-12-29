#!/usr/bin/env python3
"""Reconstruct the level tables using exact rational arithmetic."""
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from extensions.peak.rebuild import check  # noqa: E402
from extensions.field import settings  # noqa: E402


if __name__ == "__main__":
    check(settings, HERE)
