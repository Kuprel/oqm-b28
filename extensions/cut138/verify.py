#!/usr/bin/env python3
"""Check the 128-level window at ε = 0.138 and its finite cut estimates."""

from fractions import Fraction as F
from pathlib import Path
import sys
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))

from extensions.nine import verify as nine
from extensions.scale import verify as scale
from extensions.scale.verify import matrix, require


TARGETS = (
    (1042, ".140444"), (1024, ".140765"), (1000, ".141158"), (960, ".141756"),
    (900, ".142582"), (879, "1/7"), (800, ".143897"), (750, ".144561"),
    (700, ".145245"), (600, ".146725"), (512, ".1482255"), (505, ".148356"),
    (503, ".1483937"), (500, ".14845"), (425, ".15"), (400, "14/93"),
)
SQUARES = (
    (503, ".0103937", "16697625", "1.9e-16"), (503, ".01039", "2809", "6.88e-9"),
    (503, ".00793", "4.22", ".00305"), (503, ".002", "1.238", ".035438"),
    (512, ".01022", "1858", "1.55e-8"), (750, "17/3500", "3.85", ".002178"),
    (879, "17/3500", "1115", "1.67e-8"), (1024, ".002", "3.613", ".000599"),
    (1042, ".002", "5.504", ".000205"),
)


def test(length, data, left, right):
    a, h, d = data
    radius = max(abs(left-a), abs(right-a))
    return h - (length - 7)*d - length*radius**2


def main():
    # The earlier check covers the initial chain through ε = 0.12437.
    nine.main()
    unit = 2**44
    before = F(".126"), F(2669042268556, unit), F(956616302, unit)
    with patch.object(scale, "HERE", HERE):
        data = scale.check_hard("H138Tri", 7, 128)
    a, h, d = data
    require(data == (F(".138"), F(1734847358003, unit), F(1570388537, unit)), "at138")
    low = matrix("W120")[1]
    require(-low["ch"]*10/11 - 70*(a-low["eps"])**2 > h, "seven sites")
    cross = F(".135566")
    require(test(1042, before, F(".12437"), cross) > 0, "bridge to 0.135566")
    for n, target in TARGETS:
        b = F(target)
        margin = test(n, data, cross, b)
        require(n <= 1042 and cross <= b and margin > 0, "exclusion interval")
        print(f"Through {n} sites the first root exceeds {b}. Coupling {1/(2+b)}. Slack {margin}.")
    require(1/(2+F(".1483937")) == F(10000000, 21483937), "503 sites")
    for n, width, scale_factor, price in SQUARES:
        w, t, c = map(F, (width, scale_factor, price))
        require(0 < w <= F(".012") and 1 < t and 0 < c <= F(".08"), "parameters")
        require((1-a-w)*(1-6*(a+w)) >= c, "short cuts")
        require(t*(t-1)*c + t*n*w*w <= (t-1)*(h - (n-7)*d), "scaled square")
        print(f"Through {n} sites the squared charge is at least {c} on [{a-w}, {a+w}].")


if __name__ == "__main__":
    main()
