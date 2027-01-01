"""Verify the integer certificates for the four-bit inequality.

Uses only Python integers and the standard library. The row order has
the first bit varying fastest, with the first branch at bit value zero.
"""

from itertools import product
from pathlib import Path

BASE = Path(__file__).resolve().parent / "data"
S = 4000
L = 10_000_000


def check(condition):
    if not condition:
        raise ValueError("invalid matrix certificate")


def transpose(x):
    return list(map(list, zip(*x, strict=True)))


def mul(a, b):
    cols = transpose(b)
    check(len(a[0]) == len(b))
    return [[sum(x * y for x, y in zip(row, col)) for col in cols] for row in a]


def combine(*pairs):
    n, m = len(pairs[0][1]), len(pairs[0][1][0])
    for _, x in pairs:
        check(len(x) == n and all(len(row) == m for row in x))
    return [[sum(c * x[i][j] for c, x in pairs) for j in range(m)] for i in range(n)]


def rows(x, scale=1):
    return [[scale * a for a in r] for r in x]


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def read(name, n, symmetric=True):
    data = (BASE / (name + ".txt")).read_text().splitlines()
    a = [list(map(int, line.split())) for line in data]
    check(len(a) == n and all(len(r) == n for r in a))
    if symmetric:
        check(transpose(a) == a)
    return a


def charge(m, p):
    """S D on m free bits at t=p/1000, using the first-bit recursion."""
    if m == 0:
        return [[4 * p - S]]
    z = charge(m - 1, p)
    d = len(z)
    return [[z[x // 2][y // 2] if x % 2 == 0 and y % 2 == 0 else
             -z[x // 2][y // 2] - 2 * S * int((x // 2 ^ (1 % d)) == y // 2)
             if x % 2 == 1 and y % 2 == 1 else 4 * p * int(x // 2 == y // 2)
             for y in range(2 * d)] for x in range(2 * d)]


def walsh(m):
    """The reflection with its common factor 2^(-m/2) removed."""
    if m == 0:
        return [[1]]
    z = walsh(m - 1)
    return [[z[i % len(z)][j // 2] * (-1 if (j & 1 and i.bit_count() % 2) else 1)
             for j in range(2 * len(z))] for i in range(2 * len(z))]


def short(v, i):
    """Eight times the constant weight minus three adjacent weights at position i."""
    a = v[(1 << i)::(2 << i)]
    h = len(a)
    check(h in (1, 2, 4, 8))
    x = [sum(r) for r in transpose(a)]
    y = [sum(r[::2]) - sum(r[1::2]) if h > 1 else 0 for r in transpose(a)]
    return [[(8 // h) * (b * c - 3 * d * e) for c, e in zip(x, y)] for b, d in zip(x, y)]


def operators(p, side):
    # Interior uses arbitrary (v,w). At the left w=0, at the right w=-Dv.
    m = 4 if side == 0 else 3
    d = 1 << m
    v = eye(32)[:16] if side == 0 else eye(d)
    f = charge(m, p)
    h = walsh(m)
    check(mul(f, h) == mul(h, f) and mul(h, h) == rows(eye(d), d))
    u = mul(f, v)
    if side == 0:
        w = rows(eye(32)[16:], S)
        z = rows(v, S) + w
        plus = combine((1, z[:8] + z[16:24]), (1, z[8:16] + z[24:]))
        minus = rows(v[::2], S) + combine((1, w[::2]), (4 * p, v[1::2]))
        target = short(v, 0)
    else:
        w = rows(v, 0) if side == 1 else rows(u, -1)
        z = rows(v, S) + w
        plus = rows(z, int(side == 2))
        minus = rows(z, int(side == 1))
        target = rows(eye(d), 0)
        if side == 2:
            target[0][0] = 8
            for i in range(3):
                target = combine((1, target), (1, short(v, i)))
    # The last two blocks may use any positive scaling of the reflected coordinates.
    r = 4 if side == 0 else 2
    b = mul(h, combine((-1, u), (-1, w)))
    check(all(x % r == 0 for row in b for x in row))
    tests = rows(v, S) + w + rows(mul(h, v), S // r) + [[x // r for x in row] for row in b]
    return plus, minus, tests, target


def form(a, q, b):
    return mul(transpose(a), mul(q, b))


def bareiss(a):
    """Positive leading minors by fraction-free symmetric elimination."""
    check(a == transpose(a))
    prev = 1
    while a:
        pivot = a[0][0]
        check(pivot > 0)
        z = [[pivot * x - row[0] * y for x, y in zip(row[1:], a[0][1:])] for row in a[1:]]
        check(all(x % prev == 0 for row in z for x in row))
        a = [[x // prev for x in row] for row in z]
        prev = pivot


def verify(lo, hi, side):
    ends = (lo, hi)
    views = [operators(p, side) for p in ends]
    q = [read(f"q{p}", 16) for p in ends]
    n = [read(f"n{p}_{side}", len(views[0][2])) for p in ends]
    check(all(x >= 0 for mat in n for row in mat for x in row))
    dim = len(views[0][3])
    matrices = [rows(eye(dim), 0) for _ in range(4)]
    for i, j, k in product(range(2), repeat=3):
        a, b, x, t = views[i]
        c, d, y, _ = views[j]
        r = i + j + k
        matrices[r] = combine((1, matrices[r]), (L * S * S, t), (8 if side else 4, form(a, q[k], c)),
                              (-8, form(b, q[k], d)), (-8, form(x, n[k], y)))
    margins = []
    for r, mat in enumerate(matrices):
        bareiss(mat)
        e = read(f"s{lo}_{side}_{r}", dim, False)
        h = combine((1, mat), (-1, mul(transpose(e), e)))
        lower = min(2 * row[j] - sum(map(abs, row)) for j, row in enumerate(h))
        check(lower > 0)
        margins.append(lower)
    print(lo, hi, side, *margins, "PASS")


if __name__ == "__main__":
    for left, right in ((98, 130), (130, 180)):
        for branch in range(3):
            verify(left, right, branch)
