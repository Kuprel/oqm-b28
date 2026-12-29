#!/usr/bin/env python3
"""Reconstruct the stored tables from the two new sets of matrices and 12 choices of widths and centers.

This is a reproducibility check. Neither proof uses this program.
"""

import gzip
import json
from fractions import Fraction as F
from math import ceil, floor
from pathlib import Path

HERE = Path(__file__).resolve().parent
SIZE, OFFSET, UNIT, CAP = 200, 65536, 131072, 104857
# Left center, left width, right center, right width.
CHOICES = [
    (69, 402, 185, 602), (87, 265, 141, 338), (103, 205, 132, 250),
    (108, 166, 125, 175), (111, 138, 125, 140), (114, 118, 123, 108),
    (115, 102, 124, 100), (116, 89, 124, 81), (116, 76, 123, 73),
    (116, 69, 123, 60), (117, 57, 122, 48), (114, 45, 124, 38),
]


def read(name):
    with gzip.open(HERE / f"{name}.json.gz", "rt") as f:
        return json.load(f)


def constants():
    w, n = read("W064"), read("N064")
    e = F(w["u"], 4 * w["q"])
    energy, cost, d, a, b = [F(x, 2**44) for x in (w["E"], w["c"], w["d0"], *w["d"])]
    weight = cost + (798*d + 601*a + 201*b) / 2
    profile = energy, d, weight + 886*d, weight + 41*d - 12*e**2
    noise = [F(x, 2**44) for x in (n["nu"], n["dnu"], 10*n["nu"] + n["c1"] + n["c2"], n["C"])]
    return profile, noise


def base(profile, noise):
    energy, d, w1, w2 = profile
    nu, delta, c, scale = noise
    rho = F(13, 800**2)
    slope, slope2, mu = F(741, 250), F(929, 500), F(1096229, 200000000)
    q = 2**40

    def x(p):
        u = max(F(1, 250), min(F(15811897243, 45488878500), F(p, SIZE)))
        return slope * (u + F(1, 500))

    def decision(p):
        t = (x(p) - x(0)) / (1 + x(p)*x(0))
        return (2*t / (1 + t*t))**2

    def loss(p):
        u = slope2 * max(F(p, SIZE) - F(13, 1000), 0)
        rest = rho*scale * (8*rho*slope**4 + 2*mu*slope2**2)
        paid = 800*(nu + delta*F(p+1, SIZE)) + c
        return paid * (4*rho*slope**2 / (1+x(p)**2)**2 + mu / (1+u*u) + rest)

    factor = 1 + 4*rho*scale*slope**2 * (1 + 2*rho*scale*slope**2)
    factor += scale*mu * (1 + 2*rho*scale*slope2**2)
    lower, upper = floor(q*factor), ceil(q*factor)
    a = [floor(q * decision(p)) for p in range(SIZE)]
    b = [ceil(q * decision(p+1)) for p in range(SIZE)]
    lost = [ceil(q * loss(p)) for p in range(SIZE)]
    first = energy * F(199, 200)
    v0 = floor((first - w2 - 800*d + d/2) * q)
    v1, v2, v3 = ceil(energy*q/SIZE), floor(2*d*q), floor((first-w1)*q)
    table = []
    for i in range(SIZE):
        row = []
        for j in range(SIZE):
            v = v0 + i*v2 - j*v1
            rhs = min(a[i]*v, b[i]*v) - lost[i]*q
            # Divide by a factor rounded toward the side that gives the smaller signed value.
            bound = rhs // ((q // UNIT) * (upper if rhs > 0 else lower))
            if i == SIZE-1:
                bound = min(bound, (v3-j*v1) // (q // UNIT))
            row.append(min(bound + OFFSET, CAP))
        table.append(row)
    return dict(A=a, B=b, L=lost, v=[v0, v1, v2, v3], factor=upper, V=[table], W=[], levels=[])


def costs(noise, j, wl, wr):
    nu, delta, c, scale = noise
    length = 800 * 2**j
    rho = F(13, length**2)
    k0 = rho * (length * (nu + delta/SIZE + F(47, 800)*(nu+delta)) + c)
    k1 = rho * length * delta/SIZE
    x, y = (F(6866, 10000) * F(800, width)**2 for width in (wl, wr))
    a, b = (1 + z * F(5, 4) * rho * scale for z in (x, y))
    terms = [y*F(5, 4)*k0, y*k1/4, (a*b-1)*F(3, 10) + b*x*F(5, 4)*k0, b*x*k1/4]
    return [ceil(z * 2**37) for z in terms]


def weight(width, value):
    b = min(2*width, max(value, 0))
    a = 14*width - 2*b
    return 409600*a*a*b*b // (a*a + 25*b*b)**2


def side(old, other, left, t, w, c0, c1):
    result = [[10**9] * SIZE for _ in range(SIZE)]
    for p in range(SIZE):
        for s in range(SIZE):
            center = 2*(p+s) + 2
            if left:
                z = w + 2*t - 4*s - max(2*t-center, 0) - 4
                row, count = other[s], 4*s+p
            else:
                z = w + 4*p - 2*t - max(center-2*t, 0)
                row, count = other[p], 4*p+s
            lo, hi = weight(w, z), min(4096, weight(w, z+4)+1)
            cost = 1 + (c0 + c1*count) // 2**20
            value = old[p][s]
            for m in range((p+s)//2, (p+s+1)//2 + 1):
                out = result[m]
                for k, v in enumerate(row):
                    bound = v + (value-v)*(lo if value >= v else hi) // 4096 - cost
                    if bound < out[k]:
                        out[k] = bound
    return result


def rebuild():
    profile, noise = constants()
    data = base(profile, noise)
    for j, (tl, wl, tr, wr) in enumerate(CHOICES):
        old = data["V"][-1]
        a, b, c, d = costs(noise, j, wl, wr)
        columns = side(old, list(zip(*old)), False, tr, wr, a, b)
        middle = [list(row) for row in zip(*columns)]
        new = side(old, middle, True, tl, wl, c, d)
        data["W"].append(middle)
        data["V"].append([[min(v, CAP) for v in row] for row in new])
        data["levels"].append([tl, wl, tr, wr, a, b, c, d])
    data["closed"] = min(
        v - OFFSET + UNIT*(max(59-i, 0)**2 + max(j-60, 0)**2)//10000
        for i, row in enumerate(data["V"][-1]) for j, v in enumerate(row)
    )
    return data


if __name__ == "__main__":
    data = rebuild()
    stored = read("tables")
    if data != stored:
        for key in data.keys() | stored.keys():
            if data.get(key) != stored.get(key):
                print(f"Different values in {key}")
        raise SystemExit("Reconstructed tables differ")
    print("Reproduced all 1,000,000 table entries, the rounding constants and the final fit.")
