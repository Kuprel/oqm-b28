"""Check the single-insertion inequality, coefficient by coefficient, using Python integers."""

import argparse
from math import comb
from time import monotonic


def split(code, width, size):
    mask = (1 << width) - 1
    parts = []
    for _ in range(size):
        parts.append(code & mask)
        code >>= width
    if code:
        raise ArithmeticError("unexpected degree")
    return parts


def product(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out


def check(n, length):
    """All prefix lengths k and suffix lengths m with k+m <= length, including 0."""
    size = 1 << n
    limit = size - 1
    # The sum of each row of W(1) is at most 1+10*n. At most one extra
    # copy operator, of row sum n, occurs before summing over n singletons.
    bound = n * n * (1 + 10 * n) ** length
    width = bound.bit_length()
    power = [1 << j for j in range(n)]
    directed = [(3*b) & limit for b in power]
    flip = [(6*b) & limit for b in power]

    def read(v, d):
        h, s = v[0], sum(v[b] for b in power)
        a, b = split(h, width, d + 1), split(s, width, d + 1)
        for p in (a, b):
            if sum(p) > bound:
                raise ArithmeticError("packing bound")
        return a, b

    def forward(v):
        return [sum(v[x ^ (f if x & b else 0)] for b, f in zip(power, directed))
                for x in range(size)]

    def walk(v):
        w = []
        for x, u in enumerate(v):
            vacant = n - x.bit_count()
            ordinary = vacant * u
            bits = x
            while bits:
                j = (bits & -bits).bit_length() - 1
                ordinary += v[x ^ flip[j]]
                bits &= bits - 1
            marked = 2 * vacant * u + sum(v[x ^ f] for f in directed)
            w.append(u + 4 * ordinary + (marked << (width + 1)))
        return w

    empty = [1] * size
    v = empty
    baseline = []
    for d in range(length + 1):
        if d:
            v = walk(v)
        baseline.append(read(v, d))

    # Independent boundary checks. W(0) preserves a constant vector up to scale.
    if any(h[0] != (1 + 4*n)**d or s[0] != n*h[0]
           for d, (h, s) in enumerate(baseline)):
        raise ArithmeticError("unmarked counts")
    if length and baseline[1][0][1] != 6*n:
        raise ArithmeticError("one marked move")

    v = empty
    compared = equal = strict = 0
    least = None
    for m in range(length + 1):
        if m:
            v = walk(v)
        w = forward(v)
        for k in range(length + 1 - m):
            if k:
                w = walk(w)
            d = k + m
            h, s = baseline[d]
            a, b = read(w, d)
            if m == 0 and (a != [n*y for y in h] or b != [n*y for y in s]):
                raise ArithmeticError("copy of constant vector")
            if k == 0:
                # At the empty start C contributes n loops. Summed over singleton
                # starts C adds exactly the difference between two entries.
                if a != [n*y for y in h]:
                    raise ArithmeticError("empty row")
                gap = [y-z for y,z in zip(h, split(v[1], width, d+1))]
                if b != [n*y+z for y,z in zip(s, gap)]:
                    raise ArithmeticError("singleton rows")
            left, right = product(h, b), product(s, a)
            for j, (f, g) in enumerate(zip(left, right)):
                if f < g:
                    raise ArithmeticError((n, k, m, j, f, g))
                if m == 0 or j == 0:
                    if f != g:
                        raise ArithmeticError("constant term")
                else:
                    least = min(least, f-g) if least is not None else f-g
                compared += 1
                equal += f == g
                strict += f > g
    if compared != sum((j+1)*(2*j+1) for j in range(length+1)):
        raise ArithmeticError("number of comparisons")
    return comb(length+2, 2), compared, equal, strict, least


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("cases", nargs="*", default=["3:12", "5:12", "8:12"],
                    help="pairs n:L of free bits and maximum total length")
    args = ap.parse_args()
    start = monotonic()
    print("bits max_length pairs coefficients equal strict min_other seconds", flush=True)
    for case in args.cases:
        n, length = map(int, case.split(":"))
        if min(n, length) < 1:
            raise ValueError(case)
        print(n, length, *check(n, length), "%.2f" % (monotonic()-start), flush=True)


if __name__ == "__main__":
    main()
