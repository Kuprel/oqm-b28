"""Exact scalar Green moments on rotation classes. Requires python-flint."""

import argparse
from collections import Counter
from flint import fmpz, fmpz_mat, fmpz_poly

X = fmpz_poly([0, 1])


def check(condition, message):
    if not condition:
        raise ValueError(message)


def rows(n):
    size = 1 << n
    odd = [x for x in range(size) if x.bit_count() % 2]

    def rep(x):
        return min(((x << j) % size) | (x >> (n-j)) for j in range(n))

    labels = sorted(set(map(rep, odd)))
    index = {x: i for i, x in enumerate(labels)}
    tag = {x: index[rep(x)] for x in odd}
    weights = Counter(tag.values())
    data = [None] * len(labels)
    for x in odd:
        flips = Counter()
        for j in range(n):
            near = x ^ (1 << ((j+1) % n)) ^ (1 << ((j+2) % n))
            flips[tag[near], (x >> j) & 1] += 1
        r = (x.bit_count(), sorted(flips.items()))
        i = tag[x]
        if data[i] is None:
            data[i] = r
        check(data[i] == r, "inconsistent rotation class")
    return data, weights


def pencil(n, data, t):
    A = fmpz_mat(len(data), len(data))
    for i, (occ, flips) in enumerate(data):
        A[i, i] = n*occ + 2*t*occ + t*t
        for (j, bit), qty in flips:
            A[i, j] -= qty * (n*bit+t)
    return A


def scalar(n, data):
    # Integer divided differences on a consecutive grid propose a denominator.
    d = 2*len(data)
    values = [pencil(n, data, j).det() for j in range(d+1)]
    terms = []
    for j in range(1, d+2):
        terms.append(values[0])
        values = [(b-a)//j for a, b in zip(values, values[1:])]
    p = fmpz_poly()
    for j in reversed(range(len(terms))):
        p = p * (X-j) + terms[j]
    check(p[0] == p[1] == 0 and all(p[j] > 0 for j in range(2, d+1)), "scalar")
    return p


def solve(n, data, p, w):
    # Descending powers give a candidate for B(y) v(y) = p(y) w(y).
    rhs = [p*z for z in w]
    degree = max(z.degree() for z in rhs)
    col = [[fmpz(0)] * (degree+1) for _ in data]
    for k in range(degree, -1, -1):
        for i, (occ, flips) in enumerate(data):
            value = rhs[i][k] - occ * (n*col[i][k] + (2*col[i][k-1] if k else 0))
            for (j, bit), qty in flips:
                value += qty * (n*bit*col[j][k] + (col[j][k-1] if k else 0))
            if k >= 2:
                col[i][k-2] = value
            else:
                check(value == 0, "low coefficients")
    v = list(map(fmpz_poly, col))
    # Verify all polynomial identities directly, without using a determinant theorem.
    for i, (occ, flips) in enumerate(data):
        lhs = (n*occ + 2*occ*X + X*X)*v[i]
        for (j, bit), qty in flips:
            lhs -= qty*(n*bit+X)*v[j]
        check(lhs == rhs[i], "column identity")
    return v


def run(n):
    check(n >= 3, "too few sites")
    data, weights = rows(n)
    p = scalar(n, data)
    w = [fmpz_poly([1]) for _ in data]
    for _ in range(n):
        w = solve(n, data, p, w)
    r = sum(weights[i]*z for i, z in enumerate(w))
    q = p**n
    d = q.degree()
    check(r.degree() <= d and d == 2*n*len(data), "degrees")
    check(all(r[i] >= 0 for i in range(d+1)), "column total")
    check(all(r[i+1]*q[i] <= r[i]*q[i+1] for i in range(d)), "ratio")
    h = (2*(n+X)**2)**n * r - n**n*q
    check(h.degree() <= d, "upper degree")
    pos = [i for i in range(d+1) if h[i] > 0]
    neg = [i for i in range(d+1) if h[i] < 0]
    check(pos and (not neg or max(pos) < min(neg)), "threshold signs")
    print(f"N={n} classes={len(data)} degree={d} pos={max(pos)} neg={min(neg) if neg else '-'} PASS", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sizes", nargs="+", type=int)
    for n in parser.parse_args().sizes:
        run(n)
