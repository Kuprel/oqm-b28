#!/usr/bin/env python3
"""Check the variational estimates and all overlaps with exact integer arithmetic."""
import gzip
import json
import sys
from fractions import Fraction as F
from math import isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from extensions.trial.verify import require, verify  # noqa: E402


def main():
    q = F(173, 100000)
    left = F(4601, 10000)*(1+q)
    require(left == F(460895973, 10**9), "left endpoint")
    files = sorted(HERE.glob("V*.json.gz"))
    require(len(files) == 17, "expected 17 samples")
    for path in files:
        name = path.name.split(".")[0]
        print(f"Checking {name}.")
        a, delta = verify(json.loads(gzip.decompress(path.read_bytes())))
        require(a == F(int(name[1:]), 100000) and 0 < a <= F(1, 2), "wrong sample")
        h = a*a*delta*10**14
        s = F(1+isqrt(h.numerator//h.denominator), 10**7)
        require(s*s >= a*a*delta and 0 <= s < 1, "insufficient radius")
        require(a*(1-q) < left*(1-s), "missing overlap")
        left = a*(1+q)/(1+s)
        print(f"  α = {a}, sqrt(2 density) ≤ {s}. Coverage extends through {left}.")
    r = F(500, 1039)
    require(r*(1-q) < left, "right endpoint")
    require(q*q/2 == F(29929, 20000000000) < F(3, 2000000), "ceiling")
    print(f"The 17 estimates overlap through the zero at {r}.")
    print(f"Density < {q*q/2} after any zero at or above 4601/10000.")


if __name__ == "__main__":
    main()
