"""Audit packed.cpp at four field elements, applying the charge directly."""
import argparse
import hashlib
from math import comb
import subprocess

import numpy as np

P = 2**31 - 1


def require(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def direct(n, t):
    # Signed 64-bit arithmetic. For n <= 20 and |t| <= 257 a single
    # unreduced charge row is bounded in absolute value by 21*259*P.
    N = n + 1
    d = 1 << n
    ids = np.arange(d, dtype=np.int64)
    terms = []
    parity = np.ones(d, dtype=np.int64)
    prev = 0
    for j in range(N):
        terms.append((ids ^ ((1 << j) % d), parity * (t + 2*prev)))
        prev = (ids >> j) & 1
        parity = parity * (1 - 2*prev)

    def charge(v):
        w = np.zeros_like(v)
        for flip, coeff in terms:
            w += v[flip]*coeff
        return w % P

    x = np.zeros(d, dtype=np.int64)
    x[0] = 1
    for _ in range(n*n):
        x = (N*(3+t)**2*x - charge(charge(x))) % P
    return int(np.sum((x*x) % P)) % P


def check(program, n):
    m, N = n*n, n+1
    result = subprocess.run([program, str(n)], stdout=subprocess.PIPE, check=True)
    a = [int(s, 16) for s in result.stdout.splitlines()]
    require(len(a) == 2*m+1, "degree")
    require(all(c > 0 for c in a), "coefficients")
    require(sum(a) <= (1 << n)*(17*N)**(2*m), "sum")
    for t in (0, 1, -2, 257):
        v = 0
        for c in reversed(a):
            v = (v*t+c) % P
        require(v == direct(n, t), f"charge comparison at {t}")
    # Compare numerator and denominator after scaling by (3+t)^(4m).
    b = [N**(2*m)*comb(4*m, k)*3**(4*m-k) for k in range(4*m+1)]
    require(a[1]*b[0] == b[1]*a[0], "first ratio")
    require(all(a[k+1]*b[k] < a[k]*b[k+1] for k in range(1, 2*m)), "monotonicity")
    require(all(a[k]**2*b[k-1]*b[k+1] > a[k-1]*a[k+1]*b[k]**2
                for k in range(1, 2*m)), "strict log concavity")
    p = [u-4**n*v for u, v in zip(b, a+[0]*(2*m))]
    cut = next(k for k, v in enumerate(p) if v > 0)
    require(cut > 0 and all(v < 0 for v in p[:cut]) and all(v > 0 for v in p[cut:]), "split")
    digest = hashlib.sha256("".join(f"{v}\n" for v in p).encode("ascii")).hexdigest()
    print(f"n={n} sites={N} steps={2*m} degree={4*m} split={cut} "
          f"strict={2*m-1} sha256={digest}", flush=True)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("program")
    ap.add_argument("--first", type=int, default=1)
    ap.add_argument("--last", type=int, default=9)
    args = ap.parse_args()
    require(1 <= args.first <= args.last <= 20, "sizes")
    for size in range(args.first, args.last+1):
        check(args.program, size)
