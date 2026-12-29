#!/usr/bin/env python3
"""Independently check a trial using ordinary integer matrix multiplication."""
import gzip
import json
from fractions import Fraction as F
from pathlib import Path

HERE = Path(__file__).resolve().parent


def require(condition, msg):
    if not condition:
        raise ValueError(msg)


def tr(x):
    return list(zip(*x, strict=True))


def product(x, y):
    cols = tr(y)
    return [[sum(a*b for a, b in zip(row, col, strict=True)) for col in cols] for row in x]


def combine(*terms):
    n = len(terms[0][1])
    return [[sum(c*x[i][j] for c, x in terms) for j in range(n)] for i in range(n)]


def bound(m, k, name):
    n = len(m)
    worst = max(abs(m[i][j] - (n*k if i == j else 0)) for i in range(n) for j in range(n))
    require(worst <= k, name+" fails the entry test")
    print(f"  {name} passed all {n*n:,} entries. Largest deviation / allowance = {worst/k:.5g}.")


def verify(w):
    n, a, b, z, kg, kr = (w[t] for t in ("n", "a", "b", "z", "kg", "kr"))
    require(all(type(x) is int and x > 0 for x in (n, a, b, z, kg, kr)) and n <= 1024, "bad parameters")
    d = 2**106
    eye = [[int(i == j) for j in range(n)] for i in range(n)]
    left, right, potential = [], [], []
    for p in (w["even"], w["odd"]):
        for key in ("a", "b", "y"):
            m = p[key]
            h = 64*d if key == "y" else d
            require(len(m) == n and all(len(row) == n for row in m), "wrong shape")
            require(all(type(x) is int and -h <= x < h for row in m for x in row), "bad entry")
        left.append(p["a"])
        right.append(p["b"])
        potential.append(combine((1, p["y"]), (-65536*d, eye)))

    # The two rectangular off-diagonal blocks of the first swap are transposes.
    t = combine((1, product(tr(left[0]), right[1])), (1, product(tr(right[0]), left[1])))
    ts = (t, tr(t))
    j = []
    for i in (0, 1):
        y = product(product(tr(left[i]), ts[i]), right[i])
        j.append(combine((1, y), (1, tr(y))))

    for i, name in enumerate(("even", "odd")):
        x, y = left[i], right[i]
        xx, yy = product(tr(x), x), product(tr(y), y)
        bound(combine((d*d, eye), (-1, xx), (-1, yy)), kg, name+" Gram")
        cost = combine((a*a*d**6, eye), (4*b*(b+a)*d**4, yy),
                       (-4*b*b, product(product(tr(y), j[1-i]), y)), (-2*a*b*d*d, j[i]))
        drift = combine((1, product(product(tr(x), potential[i]), x)),
                        (1, product(product(tr(y), potential[1-i]), y)), (-d*d, potential[i]))
        residual = combine((z*d**5*b*b, eye), (-1, cost), (-b*b*d**3, drift))
        bound(residual, kr, name+" residual")

    return F(b, 2*b+a), F(z, d)


def main():
    w = json.loads(gzip.decompress((HERE / "trial.json.gz").read_bytes()))
    print(f"Checking both parity sectors of a {2*w['n']}-dimensional trial.")
    alpha, delta = verify(w)
    require(alpha == F(50000, 106383) < F(47, 100), "wrong coupling")
    ceiling = alpha**2*delta/2
    require(ceiling < F(227, 10**18), "insufficient margin")
    print(f"At α = {alpha}, density ≤ {ceiling} < 227/10^18.")


if __name__ == "__main__":
    main()
