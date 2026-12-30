"""Audit packed.cpp at four field elements, applying the charge directly."""
import argparse
import hashlib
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
        terms.append((ids ^ ((1 << j) % d), parity * (t + 2*prev), parity))
        prev = (ids >> j) & 1
        parity = parity * (1 - 2*prev)

    def charge(v, gamma=False):
        w = np.zeros_like(v)
        for flip, coeff, sign in terms:
            w += v[flip]*(sign if gamma else coeff)
        return w % P

    x = np.zeros(d, dtype=np.int64)
    x[0] = 1
    # C(0) delta = 0, so the vacuum stays on its own line at zero.
    if t == 0:
        y = charge(x, True)
        for _ in range(n*n):
            y = (8*N*y - charge(charge(y))) % P
        x[0] = pow(8*N, n*n, P)
    else:
        for _ in range(n*n):
            x = (N*(8+6*t+t*t)*x - charge(charge(x))) % P
        y = (charge(x)*pow(t, -1, P)) % P
    return int(np.sum((charge(x, True)*y) % P)) % P


def check(program, n):
    m, N = n*n, n+1
    result = subprocess.run([program, str(n)], stdout=subprocess.PIPE, check=True)
    a = [int(s, 16) for s in result.stdout.splitlines()]
    require(len(a) == 2*m+1, "degree")
    require(all(c > 0 and c % 4**m == 0 for c in a), "coefficients")
    require(sum(a) <= N*(1 << n)*(16*N)**(2*m), "sum")
    for t in (0, 1, -2, 257):
        v = 0
        for c in reversed(a):
            v = (v*t+c) % P
        require(v == direct(n, t), f"charge comparison at {t}")
    digest = hashlib.sha256("".join(f"{c}\n" for c in a).encode("ascii")).hexdigest()
    print(f"n={n} sites={N} steps={m} degree={2*m} "
          f"positive={len(a)} sha256={digest}", flush=True)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("program")
    ap.add_argument("--first", type=int, default=0)
    ap.add_argument("--last", type=int, default=9)
    args = ap.parse_args()
    require(0 <= args.first <= args.last <= 20, "sizes")
    for size in range(args.first, args.last+1):
        check(args.program, size)
