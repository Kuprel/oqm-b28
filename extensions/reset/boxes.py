"""Compute the coefficient boxes in ResetFinite.lean with Python integers."""

import argparse
from collections import Counter


def sector(n):
    # In this encoding a set bit means occupied, Lean uses label zero.
    # Rotation leaves the three updates unchanged up to relabeling.
    mask = (1 << n) - 1
    index = {}
    states, weights = [], []
    for x in range(1 << n):
        if x.bit_count() % 2 and x not in index:
            for j in range(n):
                y = ((x << j) | (x >> (n-j))) & mask
                if y in index:
                    break
                index[y] = len(states)
            else:
                j = n
            states.append(x)
            weights.append(j)
    assert len(index) == sum(weights) == (1 << (n-1))
    a, r = [], []
    for i, x in enumerate(states):
        ordinary, extra = Counter(), Counter()
        for j in range(n):
            y = x ^ (1 << ((j+1) % n)) ^ (1 << ((j+2) % n))
            h = index[y]
            if (x >> j) & 1:
                ordinary[h] += 1
            else:
                ordinary[i] += 1
                extra[i] += 1
                extra[h] += 1
        a.append(list(ordinary.items()))
        r.append(list(extra.items()))
    return weights, a, r


def row(m, v):
    return [sum(c*v[j] for j, c in t) for t in m]


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def advance(v, a, r):
    # Multiplication by I + (1+X) A + X R.
    out = [[0]*len(a)]
    for col in v:
        u = row(a, col)
        w = row(r, col)
        out[-1] = [s + x + t for s, x, t in zip(out[-1], col, u)]
        out.append([x+y for x, y in zip(u, w)])
    return out


def extend(vec, m):
    # Multiply each column, then each row, by the same polynomial.
    def one(m):
        out = []
        for r in zip(*m):
            z = [0]*(len(r)+len(vec)-1)
            for a, x in enumerate(r):
                for b, y in enumerate(vec):
                    z[a+b] += x*y
            out.append(z)
        return out
    return one(one(m))


def box(n, v, weights, r):
    w = [row(r, col) for col in v]
    starts = [dot(weights, x) for x in v]
    marks = [dot(weights, x) for x in w]
    products = [[a*b for a, b in zip(weights, x)] for x in v]
    right = extend(marks, [[dot(c, d) for d in v] for c in products])
    left = extend(starts, [[dot(c, d) for d in w] for c in products])
    eq = gt = bad = 0
    for i, r1 in enumerate(right):
        for j, val in enumerate(r1):
            d = val - n*left[i][j]
            if d < 0:
                print("counterexample", n, len(v)-1, i, j, d, flush=True)
                bad += 1
            elif d == 0:
                eq += 1
            else:
                gt += 1
    assert eq + gt + bad == (2*len(v)-1)**2
    return eq, gt, bad


def main():
    p = argparse.ArgumentParser()
    p.add_argument("N", type=int, nargs="+")
    p.add_argument("-k", "--length", type=int, default=16)
    args = p.parse_args()
    print("sites orbits length equality strict failed")
    for n in args.N:
        if n < 3 or args.length < 0:
            p.error("require N >= 3, length >= 0")
        weights, a, r = sector(n)
        v = [[1]*len(a)]
        checks = [box(n, v, weights, r)]
        for _ in range(args.length):
            v = advance(v, a, r)
            checks.append(box(n, v, weights, r))
        result = list(map(sum, zip(*checks)))
        print(n, len(a), args.length, *result, flush=True)
        if result[-1]:
            raise SystemExit(1)


if __name__ == "__main__":
    main()
