#!/usr/bin/env python3
"""Rebuild all integer tables from the rational settings, without a numerical solver."""

import sys
from fractions import Fraction as F
from math import ceil, floor
from pathlib import Path
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from extensions.count import rebuild as prior  # noqa: E402


def costs(noise, j, wl, wr):
    nu, delta, c, scale = noise
    blocks = 2**j
    length = 800*blocks
    rho = F(13, length**2)
    k0 = rho*(length*(nu+delta/200) + 71*(blocks-1)*(nu+delta) + c)
    k1 = rho*length*delta/200
    x, y = (F(6866, 10000)*F(800, width)**2 for width in (wl, wr))
    a, b = (1 + z*F(5, 4)*rho*scale for z in (x, y))
    terms = [y*F(5, 4)*k0, y*k1/4, (a*b-1)*F(1, 10)+b*x*F(5, 4)*k0, b*x*k1/4]
    return [ceil(z*2**37) for z in terms]


def base(profile, noise, cfg):
    """Build the first table with the normalization correction and the right grid."""
    energy, d, w1, w2 = profile
    size, offset, unit, den = prior.SIZE, prior.OFFSET, prior.UNIT, prior.DEN
    nu, delta, c, scale = noise
    rho, rate, q = F(13, 800**2), prior.mu(cfg), 2**40
    if rate != cfg.RATE:
        raise ValueError("rate differs from the stored choice")
    u = prior.envelope(rate, cfg)
    m = F(5, 3)*cfg.SLOPE
    length = 2*cfg.SLOPE**2/(1+cfg.ORIGIN**2)**2
    rest = rho*scale * (rho*m**2*length + 4*rate*cfg.LIP**2)
    factor = 1 + rho*scale*m**2 + scale*(rate + rest)
    first = energy * F(199, 200)
    v1, v3 = ceil(energy*q/size), floor((first-w1)*q)
    energy *= F(801, 800)
    first = energy * F(199, 200)
    table = [[104857]*size for _ in range(size)]
    a, b = [], []
    for k, value in enumerate(u):
        x, s2 = prior.ramp(k, cfg)
        pay = rate * F(den**2-value**2, den**2+value**2)**2
        if F(11, 25)*(m/(1+x*x))**2*(4*k+13) > pay*800**2:
            raise ValueError(f"insufficient normalization correction at count {k}")
        loss = (800*nu + k*delta + c) * (rho*m**2/(1+x*x)**2 + pay + rest)
        intercept = s2*(first - w2 - d*(800-F(k+1, 2))) - loss
        a.append(q + floor(q*intercept/factor))
        b.append(ceil(q*s2*energy/size/factor))
        row = table[min(k//4, size-1)]
        for j in range(size):
            row[j] = min(row[j], offset+(a[k]-q-j*b[k])//(q//unit))
    for j in range(size):
        table[-1][j] = min(table[-1][j], offset+(v3-j*v1)//(q//unit))
    return dict(A=a, B=b, L=u, v=[0, v1, 0, v3], factor=0, V=[table], W=[], levels=[])


def check(cfg):
    with patch.object(prior, "costs", costs), patch.object(prior, "reach", cfg), patch.object(prior, "base", base):
        with patch.object(prior, "CAP", 78643):
            data = prior.rebuild(cfg)
    with patch.object(prior, "HERE", HERE):
        stored = prior.read(cfg.TABLE)
    if data != stored:
        raise SystemExit(f"Reconstructed tables differ for {cfg.TABLE}")
    count = 200**2*(2*cfg.LEVELS+1)
    print(f"Reproduced all {count:,} entries of {cfg.TABLE}, rounding constants and the final fit.")


if __name__ == "__main__":
    from extensions.depth.bands import profiles
    for cfg in profiles():
        check(cfg)
