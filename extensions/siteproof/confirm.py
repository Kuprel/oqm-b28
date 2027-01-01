"""Propose signed vectors and verify the two end points with integers."""

import argparse
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cutdata"))
from verify import SCALE, apply, read, require, verify


def check(n, i, p, h, w, z, a):
    """Given the original cut enclosure, every step here uses integers."""
    require(0 < i < n and len(a) == 1 << n, "bad site or vector length")
    bit = 1 << i
    for j in range(1 << n):
        if j & bit:
            sign = (-1)**(j % bit).bit_count()
            require(sign * a[j] >= 0, "wrong sign on the occupied row")
    lower = None
    for endpoint in (p - h, p + h):
        b = apply(n, a, endpoint, SCALE)
        for j, s in enumerate(b):
            if not j & bit:
                sign = (-1)**(j % bit).bit_count()
                s += SCALE * (sign * w[j + bit] - z[j + bit])
            if lower is None or s < lower:
                lower = s
    require(lower > 0, "strict inequality failed")
    return lower


def blocks(n, i, t):
    """Twist the occupied sector by parity to make the joining block diagonal."""
    import numpy as np
    import scipy.sparse as sp

    d = 1 << (n - 1)
    k = np.arange(d, dtype=np.int32)
    bit = 1 << i
    x = k + (k // bit) * bit
    parity = 1. - 2.*(np.bitwise_count(x % bit) % 2)
    f = t + 2.*((x >> (i-1)) & 1)
    A = sp.csr_matrix((d, d))
    B = sp.csr_matrix((d, d))
    for j in range(n+1):
        if j == i:
            continue
        a = t + 2.*(((x << 1) >> j) & 1)
        b = t + 2.*((((x+bit) << 1) >> j) & 1)
        if j == n:
            a -= 1
            b -= 1
        s = 1. - 2.*(np.bitwise_count(x % (1 << j)) % 2)
        l = k ^ ((1 << (j - int(j > i))) % d)
        A += sp.csr_matrix((s*a, (k, l)), shape=(d, d))
        B += sp.csr_matrix((s*b*(-1 if j > i else 1)*parity*parity[l], (k, l)), shape=(d, d))
    Kt = sp.diags(f) - A @ sp.diags(1/f) @ B
    Kt.data[abs(Kt.data) < 1.e-11] = 0.
    Kt.eliminate_zeros()
    return Kt.tocsr(), A, B, parity, f, x


def search(Kt, v, parity, power, target, steps):
    """Projected gradient search for a nonnegative multiplier."""
    import numpy as np
    import scipy.sparse as sp

    r = v**(-power)
    H = sp.diags(r) @ Kt
    d = np.asarray(H.power(2).sum(axis=0)).reshape(-1)**-.5
    H = (H @ sp.diags(d)).tocsr()
    back = H.T.tocsr()
    l = np.random.default_rng(124).normal(size=len(v))
    for j in range(25):
        l = back @ (H @ l)
        lam = np.linalg.norm(l)
        l /= lam
    c = np.zeros_like(v)
    w = c.copy()
    for j in range(steps):
        yp = parity*v + Kt @ (d*w)
        if np.min(yp/v) > .04*target:
            return d*w
        err = np.minimum(0., yp-target*v)
        h = np.maximum(w - (1/(lam*1.05))*(back @ (r*err)), 0.)
        w = np.maximum(h + ((j % 400)/(j % 400 + 3))*(h-c), 0.)
        c = h
    return None


def propose(n, i, t, w):
    import numpy as np

    Kt, A, B, parity, f, x = blocks(n, i, t)
    v = np.array(w, dtype=float)[x + (1 << i)] / float(SCALE)
    for power, target in ((0., .024), (.25, .01), (.5, .004), (0., .002)):
        c = search(Kt, v, parity, power, target, 4000)
        if c is None:
            continue
        a = np.empty(len(w), dtype=float)
        a[x + (1 << i)] = parity*c
        s = parity*v + Kt @ c
        delta = parity*v/f
        eps = min(.0001, .3 / np.max(abs(A @ delta) / s))
        a[x] = -(B @ c)/f + eps*delta
        return [round(float(e)*SCALE) for e in a]
    raise ArithmeticError(f"No proposal at n={n} i={i}")


def run(path, length):
    verify(path)
    n, p, h, _, w, _, z, digest = read(path)
    require(n == length, "wrong length")
    results = []
    for i in range(1, n):
        a = propose(n, i, p/SCALE, w)
        lower = check(n, i, p, h, w, z, a)
        results.append(lower)
        if n >= 17:
            print(f"checked {n} {i}", flush=True)
    print(f"n={n} sites={len(results)} minimum={min(results)} sha256={digest} PASS", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    parser.add_argument("sizes", type=int, nargs="+")
    args = parser.parse_args()
    for n in args.sizes:
        run(args.folder / f"cut{n}.bin", n)
