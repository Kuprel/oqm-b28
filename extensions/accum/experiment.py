"""Check the summed forward-mark inequality, coefficient by coefficient, using Python integers."""

import argparse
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


def check(n, length):
    """Every length k <= length and every combined number of marks i <= 2*k."""
    size = 1 << n
    limit = size - 1
    # Sum of each row of W(1) <= 1+10*n. At most k choices of one
    # distinguished mark, and at most n singleton starting states.
    bound = n * length * (1 + 10 * n) ** length
    width = (bound * bound).bit_length()
    power = [1 << j for j in range(n)]
    directed = [(3*b) & limit for b in power]
    flip = [(6*b) & limit for b in power]

    def step(v, y):
        out, picked = [], []
        for x in range(size):
            vacant = n - x.bit_count()
            a, b, c = vacant * v[x], vacant * y[x], vacant * v[x]
            bits = x
            while bits:
                j = (bits & -bits).bit_length() - 1
                a += v[x ^ flip[j]]
                b += y[x ^ flip[j]]
                c += v[x ^ directed[j]]
                bits &= bits - 1
            m = 2 * vacant * v[x] + sum(v[x ^ f] for f in directed)
            r = 2 * vacant * y[x] + sum(y[x ^ f] for f in directed)
            out.append(v[x] + 4 * a + (m << (width + 1)))
            picked.append(y[x] + 4 * b + ((r + c) << (width + 1)))
        return out, picked

    v, y = [1] * size, [0] * size
    compared = equal = strict = 0
    least = None
    for k in range(length + 1):
        if k:
            v, y = step(v, y)
        h, s = v[0], sum(v[b] for b in power)
        a, b = y[0], sum(y[z] for z in power)
        H, S, A, B = [split(p, width, k+1) for p in (h, s, a, b)]
        if max(map(sum, (H, S, A, B))) > bound:
            raise ArithmeticError("packing bound")
        if H[0] != (1 + 4*n)**k or S[0] != n * H[0] or A[0] or B[0]:
            raise ArithmeticError("unmarked counts")
        if k and (A[1] != 2*n*k*(1 + 4*n)**(k-1) or B[1] != n*A[1]):
            raise ArithmeticError("one distinguished move")
        if k == 1 and (H[1] != 6*n or S[1] != n*(6*n-4)):
            raise ArithmeticError("one step")
        for j in range(k+1):
            if A[j] > j*H[j] or B[j] > j*S[j]:
                raise ArithmeticError("distinguished subset")
        left, right = [split(p, width, 2*k+1) for p in (h*b, s*a)]
        if sum(left) != sum(H)*sum(B) or sum(right) != sum(S)*sum(A):
            raise ArithmeticError("product carry")
        for i, (f, g) in enumerate(zip(left, right)):
            if f < g:
                raise ArithmeticError((n, k, i, f, g))
            if i <= 1:
                if f != g:
                    raise ArithmeticError("too few marks")
            else:
                least = min(least, f-g) if least is not None else f-g
            compared += 1
            equal += f == g
            strict += f > g
    if compared != (length+1)**2:
        raise ArithmeticError("number of comparisons")
    return compared, equal, strict, least


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("cases", nargs="*", default=["3:12", "5:12", "8:12"],
                    help="pairs n:L of free bits and maximum total length")
    args = ap.parse_args()
    start = monotonic()
    print("bits max_length coefficients equal strict min_other seconds", flush=True)
    for case in args.cases:
        n, length = map(int, case.split(":"))
        if min(n, length) < 1:
            raise ValueError(case)
        print(n, length, *check(n, length), "%.2f" % (monotonic()-start), flush=True)


if __name__ == "__main__":
    main()
