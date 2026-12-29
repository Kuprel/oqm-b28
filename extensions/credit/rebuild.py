#!/usr/bin/env python3
"""Rebuild the cut tables from the integer weights and rational bounds."""
import sys
from fractions import Fraction as F
from math import ceil, floor
from pathlib import Path
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from extensions.count import rebuild as prior  # noqa: E402
from extensions.depth.rebuild import costs  # noqa: E402


def base(profile, noise, cfg):
    energy, d, w1, w2 = profile
    nu, delta, c, scale = noise
    unit, offset, den = prior.UNIT, prior.OFFSET, 2**40
    v1, v3 = ceil(energy*den/200), floor((energy*F(199, 200)-w1)*den)
    energy *= F(801, 800)
    a, b = [], []
    table = [[104857]*200 for _ in range(200)]
    nu1, delta1, c1 = cfg.PLUS
    for k, (u, g, t, r) in enumerate(cfg.WEIGHTS):
        if k*u*u + scale*(g*g+t*t) + r*r > den**2 or g > u or u*u > g*g+t*t:
            raise ValueError(f"invalid row {k}")
        for j in range(max(0, k-13), k):
            x, y, v, z = cfg.WEIGHTS[j]
            if x*u > y*g+v*t:
                raise ValueError(f"invalid product from {j} to {k}")
            if 2*(den**2 - j*x*u - z*r) > (k-j+2*scale)*(g*y+t*v):
                raise ValueError(f"invalid change from {j} to {k}")
        weight = F(k*u*u, den**2)
        loss = (800*nu+k*delta+c)*F(t*t, den**2) + (800*nu1+k*delta1+c1)*F(g*g, den**2)
        intercept = weight*(energy*F(199, 200) - w2 - d*(800-F(k+1, 2))) - loss
        a.append(den + floor(den*intercept))
        b.append(ceil(den*weight*energy/200))
        row = table[min(k//4, 199)]
        for j in range(200):
            row[j] = min(row[j], offset+(a[k]-den-j*b[k])//(den//unit))
    for j in range(200):
        table[-1][j] = min(table[-1][j], offset+(v3-j*v1)//(den//unit))
    u, g, t, r = map(list, zip(*cfg.WEIGHTS))
    return dict(A=a, B=b, L=u, G=g, T=t, R=r, v=[0, v1, 0, v3], factor=0, V=[table], W=[], levels=[])


def check():
    from extensions.credit import settings as cfg
    with patch.object(prior, "costs", costs), patch.object(prior, "reach", cfg), patch.object(prior, "base", base):
        with patch.object(prior, "CAP", 78643):
            data = prior.rebuild(cfg)
    with patch.object(prior, "HERE", HERE):
        stored = prior.read(cfg.TABLE)
    if data != stored:
        raise SystemExit("Reconstructed tables differ.")
    print(f"Reproduced all {200**2*(2*cfg.LEVELS+1):,} entries, rounding constants and the final fit.")


if __name__ == "__main__":
    check()
