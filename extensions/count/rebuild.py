#!/usr/bin/env python3
"""Reconstruct the stored tables from the count envelope and the doubling parameters.

This is a reproducibility check. Neither proof uses this program.
"""

import sys
import gzip
import json
from fractions import Fraction as F
from math import ceil, floor
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from extensions.count import settings, reach  # noqa: E402
from extensions.interval.rebuild import costs, side  # noqa: E402

SIZE, OFFSET, UNIT, CAP = 200, 65536, 131072, 104857


def read(name):
    with gzip.open(HERE / f"{name}.json.gz", "rt") as f:
        return json.load(f)


def constants(cfg):
    n = read("N066")
    noise = [F(x, 2**44) for x in (n["nu"], n["dnu"], 10*n["nu"] + n["c1"] + n["c2"], n["C"])]
    if cfg is reach:
        nu, delta, c12 = cfg.NOISE
        noise[:3] = [nu, delta, 10*nu + 2*c12]
    return cfg.PROFILE, noise


# All constants are rational. The second profile uses the half-angle parameter u.
DEN = 2**24


def ramp(k, cfg):
    x = cfg.ORIGIN + cfg.SLOPE * min(cfg.HIGH, F(k, 800))
    z = (x-cfg.ORIGIN)/(1+x*cfg.ORIGIN)
    return x, (2*z/(1+z*z))**2


def mu(cfg):
    peak = max(ramp(k, cfg)[1]/k for k in range(1, 801))
    return F(ceil(10**9 * cfg.SLACK * peak), 10**9)


def envelope(rate, cfg):
    """Take the largest dyadic parameter consistent with payment, then enforce both slope limits."""
    bounds = []
    for k in range(801):
        y = ramp(k, cfg)[1]
        lo, hi = 0, DEN+1
        while hi-lo > 1:
            mid = (hi+lo)//2
            if y*(DEN**2+mid**2)**2 <= k*rate*(DEN**2-mid**2)**2:
                lo = mid
            else:
                hi = mid
        bounds.append(lo)
    limit = floor(DEN * cfg.LIP/800)
    for seq in (range(1, 801), range(799, -1, -1)):
        for k in seq:
            bounds[k] = min(bounds[k], bounds[k-seq.step] + limit)
    return bounds


def base(profile, noise, cfg):
    energy, d, w1, w2 = profile
    nu, delta, c, scale = noise
    rho, rate, q = F(13, 800**2), mu(cfg), 2**40
    if rate != cfg.RATE:
        raise ValueError("rate differs from the stored choice")
    u = envelope(rate, cfg)
    rest = rho*scale * (8*rho*cfg.SLOPE**4 + 4*rate*cfg.LIP**2)
    factor = 1 + 4*rho*scale*cfg.SLOPE**2 + scale*(rate + rest)
    first = energy * F(199, 200)
    v1, v3 = ceil(energy*q/SIZE), floor((first-w1)*q)
    table = [[CAP]*SIZE for _ in range(SIZE)]
    a, b = [], []
    for k, value in enumerate(u):
        x, s2 = ramp(k, cfg)
        pay = rate * F(DEN**2-value**2, DEN**2+value**2)**2
        loss = (800*nu + k*delta + c) * (4*rho*cfg.SLOPE**2/(1+x*x)**2 + pay + rest)
        intercept = s2*(first - w2 - d*(800-F(k+1, 2))) - loss
        a.append(q + floor(q*intercept/factor))
        b.append(ceil(q*s2*energy/SIZE/factor))
        row = table[min(k//4, SIZE-1)]
        for j in range(SIZE):
            row[j] = min(row[j], OFFSET+(a[k]-q-j*b[k])//(q//UNIT))
    for j in range(SIZE):
        table[-1][j] = min(table[-1][j], OFFSET+(v3-j*v1)//(q//UNIT))
    return dict(A=a, B=b, L=u, v=[0, v1, 0, v3], factor=0, V=[table], W=[], levels=[])


def rebuild(cfg):
    profile, noise = constants(cfg)
    data = base(profile, noise, cfg)
    for j, (tl, wl, tr, wr) in enumerate(cfg.CHOICES):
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


def check(cfg):
    data = rebuild(cfg)
    stored = read(cfg.TABLE)
    if data != stored:
        for key in data.keys() | stored.keys():
            if data.get(key) != stored.get(key):
                print(f"Different values in {key}")
        raise SystemExit("Reconstructed tables differ")
    count = SIZE**2*(2*cfg.LEVELS+1)
    print(f"Reproduced all {count:,} entries of {cfg.TABLE}, the rounding constants and the final fit.")


if __name__ == "__main__":
    check(settings)
    check(reach)
