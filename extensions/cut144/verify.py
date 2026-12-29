#!/usr/bin/env python3
"""Check the 128-level window at ε = 0.144 and its finite cut estimates."""

from fractions import Fraction as F
from pathlib import Path
import sys
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))

from extensions.cut138 import verify as prev
from extensions.scale import verify as scale
from extensions.scale.verify import matrix, require


TARGETS = (
    (700, "0.14562503"),
    (675, "0.14658422"),
    (650, "0.14732057"),
    (640, "0.14758616"),
    (625, "0.14796511"),
    (610, "0.14832717"),
    (600, "0.14856172"),
    (580, "0.14901944"),
    (560, "0.1494675"),
    (550, "0.14968956"),
    (525, "0.15024323"),
    (520, "0.15035417"),
    (512, "0.1505321"),
    (511, "0.15055439"),
    (510, "0.15057669"),
    (505, "0.15068837"),
    (503, "0.15073313"),
    (501, "0.15077795"),
    (500, "0.15080039"),
    (490, "0.15102566"),
    (480, "0.15125288"),
    (450, "0.15195001"),
    (425, "0.15255439"),
    (400, "0.15318691"),
    (375, "0.15385481"),
    (350, "0.15456656"),
    (325, "0.1553324"),
    (300, "0.15616509"),
)
SQUARES = (
    (503, "673313/100000000", "1082743856871/1000000", "389/20000000000000000"),
    (503, "673/100000", "268362043/125000", "4947/1000000000000"),
    (503, "1/500", "1422553/1000000", "563/50000"),
    (512, "1/500", "90081/62500", "1051/100000"),
    (600, "1/500", "445181/250000", "3937/1000000"),
    (503, "76/11625", "8610069/250000", "961/50000000"),
    (400, "3/1000", "742447/500000", "1531/100000"),
)


def test(length, data, left, right):
    a, h, d = data
    radius = max(abs(left-a), abs(right-a))
    return h - (length - 7)*d - length*radius**2


def main():
    prev.main()
    unit = 2**44
    with patch.object(scale, "HERE", HERE):
        data = scale.check_hard("H144Tri", 7, 128)
    a, h, d = data
    require(data == (F("18/125"), F(1329327175219, unit), F(1871295527, unit)), "at144")
    low = matrix("W120")[1]
    require(-low["ch"]*10/11 - 70*(a-low["eps"])**2 > h, "seven sites")
    require(a < F(dict(prev.TARGETS)[750]), "previous bound through 750 sites")
    cross = a
    print("Certificate at 0.144")
    for n, target in TARGETS:
        b = F(target)
        margin = test(n, data, cross, b)
        require(n <= 750 and cross <= b and margin > 0, "exclusion interval")
        print(f"Through {n} sites the first root exceeds {b}. Coupling {1/(2+b)}. Slack {margin}.")
    require(1/(2+F("0.15073313")) == F(100000000, 215073313), "503 sites")
    for n, width, scale_factor, price in SQUARES:
        w, t, c = map(F, (width, scale_factor, price))
        require(0 < w <= F(".012") and 1 < t and 0 < c <= F(".05"), "parameters")
        require((1-a-w)*(1-6*(a+w)) >= c, "short cuts")
        require(t*(t-1)*c + t*n*w*w <= (t-1)*(h - (n-7)*d), "scaled square")
        print(f"Through {n} sites the squared charge is at least {c} on [{a-w}, {a+w}].")


if __name__ == "__main__":
    main()
