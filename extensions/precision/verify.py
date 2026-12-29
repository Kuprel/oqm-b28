#!/usr/bin/env python3
"""Independent integer checks of both parity sectors and the final bound."""
import gzip
import json
import sys
from fractions import Fraction as F
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from extensions.trial.verify import require, verify  # noqa: E402


def main():
    w = json.loads(gzip.decompress((HERE / "precision.json.gz").read_bytes()))
    print(f"Checking both parity sectors of a {2*w['n']}-dimensional trial.")
    alpha, delta = verify(w)
    require(alpha == F(50000, 106383) < F(47, 100), "wrong coupling")
    ceiling = alpha**2*delta/2
    require(ceiling < F(195, 10**24), "insufficient margin")
    print(f"At α = {alpha}, density ≤ {ceiling} < 195/10^24.")


if __name__ == "__main__":
    main()
