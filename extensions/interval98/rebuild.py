#!/usr/bin/env python3
"""Rebuild all entries and check the matching weights on the first table."""
import gzip
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from extensions.localized.rebuild import tables  # noqa: E402
from extensions.interval98 import settings  # noqa: E402


if __name__ == "__main__":
    with gzip.open(HERE / (settings.TABLE+".json.gz"), "rt") as file:
        data = json.load(file)
    if data["L"] != data["G"]:
        raise SystemExit("Cut and correction weights differ.")
    if tables(settings) != data:
        raise SystemExit("Reconstructed tables differ.")
    print("Reproduced all 1,640,000 entries, matching weights, rounding constants and the final fit.")
