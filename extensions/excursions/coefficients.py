"""Finite tests of the excursion criterion. Requires python-flint."""

import argparse
import hashlib
import os
from flint import fmpz_poly as Poly


def check(ok, context):
    if not ok:
        raise ValueError(context)


def charge(m, t, v):
    """Direct recursion on the signed charge. The lowest bit comes first."""
    if m == 0:
        return [t * v[0]]
    x, y = v[::2], v[1::2]
    a = charge(m - 1, t, x)
    b = charge(m - 1, t, y)
    w = [0] * len(v)
    mask = int(m > 1)
    for i in range(len(x)):
        w[2*i] = a[i] + t*y[i]
        w[2*i+1] = t*x[i] - b[i] - 2*y[i ^ mask]
    return w


def operators(m):
    dim = 1 << m
    flips = [(3 << j) % dim for j in range(m)]
    # U is the ordinary block. In V the initial preceding bit is one.
    vacuum = Poly([8*(m+1)+8, 6*(m+1)+4])
    penalty = Poly([4, 4])
    weight = (Poly([0, 2]), Poly([4, 2]))
    diag = [vacuum - i.bit_count()*penalty for i in range(dim)]

    def apply(v, rev):
        out = []
        for i, x in enumerate(v):
            d = diag[i] - penalty if rev else diag[i]
            y = d*x
            for j, mask in enumerate(flips):
                prev = (i >> (j-1)) & 1 if j else rev
                y += weight[prev]*v[i ^ mask]
            out.append(y)
        return out

    # Both pencils are affine. Compare every column at zero and one
    # against the charge recursion at the smaller sizes.
    if m <= 6:
        for k in range(dim):
            x = [int(i == k) for i in range(dim)]
            for rev in (0, 1):
                y = apply(list(map(Poly, x)), rev)
                for t in (0, 1):
                    w = charge(m, t, charge(m, t, x))
                    c = (m+1)*(8+6*t+t*t)+8+4*t
                    for i in range(dim):
                        a = c*x[i] - w[i] - rev*4*((1+t)*x[i] - x[i ^ flips[0]])
                        check(y[i](t) == a, (m, i, k, rev, t))
    return apply


def run(m, steps):
    apply = operators(m)
    p = [Poly(int(i == 0)) for i in range(1 << m)]
    q = [Poly() for _ in p]
    digest = hashlib.sha256()
    count = 0
    for k in range(1, steps+1):
        q = [x + 2*p[i ^ 1] for i, x in enumerate(apply(q, 1))]
        p = apply(p, 0)
        a = 2*sum(x*q[i ^ 1] for i, x in enumerate(p))
        b = sum(x*x for x in p)
        check((a.degree(), b.degree()) == (2*k-1, 2*k), (m, k, "degrees"))
        check(all(b[i] > 0 for i in range(2*k+1)), (m, k, "denominator"))
        for i in range(2*k):
            # Positive denominators make the adjacent tests sufficient.
            check(a[i]*b[i+1] >= a[i+1]*b[i], (m, k, i))
            count += 1
        for f in (a, b):
            digest.update((" ".join(map(str, f.coeffs())) + "\n").encode())
    print(m, steps, count, digest.hexdigest(), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--last", type=int, default=12)
    parser.add_argument("--first", type=int, default=1)
    parser.add_argument("--steps", type=int)
    args = parser.parse_args()
    if hasattr(os, "nice"):
        os.nice(max(0, 10 - os.nice(0)))
    check(1 <= args.first <= args.last, "range")
    check(args.steps is None or args.steps >= 1, "steps")
    for m in range(args.first, args.last+1):
        run(m, args.steps or (160 if m < 5 else 70 if m < 8 else 36))
