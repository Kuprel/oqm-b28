"""Exact integer check of the vacuum return polynomials using python-flint."""
import argparse
import hashlib
from math import comb

from flint import fmpz


def require(test, msg):
    if not test:
        raise ArithmeticError(msg)


def vacuum(n, m, bits):
    N, d = n+1, 1 << n
    flips = [(3 << j) & (d-1) for j in range(n)]
    x = [fmpz(i == 0) for i in range(d)]
    for _ in range(m):
        z = []
        for i in range(d):
            h = i.bit_count()
            a, b = (9*N - 4*h)*x[i], (6*N - 4*h)*x[i]
            for j, mask in enumerate(flips):
                v = x[i ^ mask]
                b += 2*v
                if j and (i >> (j-1)) & 1:
                    a += 4*v
            z.append(a+(b << bits))
        x = z
    return sum(u*u for u in x)


def charge(n, t, x):
    y = []
    for i in range(1 << n):
        parity, prev, value = 1, 0, 0
        for j in range(n):
            value += parity*(t+2*prev)*x[i ^ (1 << j)]
            prev = (i >> j) & 1
            parity *= 1-2*prev
        y.append(value+parity*(t+2*prev)*x[i])
    return y


def verify(n):
    m, N = n*n, n+1
    bound = fmpz(17*N)**(2*m) * (1 << n)
    bits = bound.bit_length()
    value = vacuum(n, m, bits)
    base = fmpz(1) << bits
    a = []
    for k in range(2*m+1):
        value, digit = divmod(value, base)
        require(0 < digit <= bound, "digit")
        a.append(digit)
    require(value == 0 and sum(a) <= bound, "degree or sum")
    for t in (0, 1, -2):
        x = [fmpz(i == 0) for i in range(1 << n)]
        for _ in range(m):
            y = charge(n, t, charge(n, t, x))
            x = [N*(3+t)**2*v-w for v, w in zip(x, y)]
        b = fmpz(0)
        for c in reversed(a):
            b = b*t+c
        require(sum(v*v for v in x) == b, "charge comparison")

    # Compare numerator and denominator after scaling by (3+t)^(4m).
    b = [fmpz(N)**(2*m)*comb(4*m, k)*fmpz(3)**(4*m-k) for k in range(4*m+1)]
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
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--first", type=int, default=1)
    parser.add_argument("--last", type=int, default=9)
    args = parser.parse_args()
    require(1 <= args.first <= args.last, "sizes")
    for size in range(args.first, args.last+1):
        verify(size)
