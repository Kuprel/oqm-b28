"""Count positive roots of det D_n at small lengths, with exact integer arithmetic.

Default backend: Python 3.10 or later, standard library only.
Optional independent backend: python-flint (tested with 0.9.0).
"""
import argparse


def charge(n, e):
    """Rows of D_n(e) from Cut/Cube.lean, indexed by the outermost bit first."""
    rows = [{0: e - 1}]
    for _ in range(n):
        d = len(rows)
        out = [dict(row) for row in rows]
        for i, row in enumerate(rows):
            out[i][d + i] = e
            lower = {d + j: -v for j, v in row.items()}
            lower[i] = e
            # T_0 = 1. Otherwise T exchanges the two halves.
            k = d + (i ^ (d // 2))
            lower[k] = lower.get(k, 0) - 2
            out.append(lower)
        rows = out
    return rows


def product(a, b):
    out = []
    for row in a:
        acc = {}
        for j, v in row.items():
            for k, w in b[j].items():
                acc[k] = acc.get(k, 0) + v*w
        out.append({k: v for k, v in acc.items() if v})
    return out


def charpoly(rows):
    """Descending coefficients by expanding the Schur complement at infinity.

    For a leading scalar a, row r, column c, and trailing block B, multiply
    det(tI-B) by t-a-sum_{j>=0} (r B^j c) / t^(j+1). Keep nonnegative powers.
    """
    p = [1]
    for i in reversed(range(len(rows))):
        size = len(p) - 1
        factors = [1, -rows[i].get(i, 0)]
        tail = rows[i+1:]
        column = [row.get(i, 0) for row in tail]
        r = [(j-i-1, v) for j, v in rows[i].items() if j > i]
        block = [[(j-i-1, v) for j, v in row.items() if j > i] for row in tail]
        for k in range(size):
            factors.append(-sum(v*column[j] for j, v in r))
            if k + 1 < size:
                column = [sum(v*column[j] for j, v in row) for row in block]
        p = [sum(factors[k-j]*p[j] for j in range(min(k, size)+1))
             for k in range(size+2)]
    return p


def polynomial(n, use_flint):
    d = charge(n, 0)
    c = [{j: v - d[i][j] for j, v in row.items()}
         for i, row in enumerate(charge(n, 1))]
    if product(c, c) != [{i: n+1} for i in range(len(c))]:
        raise ArithmeticError("linear part does not square to (n+1)I")
    # C D_n(e) = (n+1)e I - M, so t=(n+1)e preserves root signs.
    if use_flint:
        from flint import fmpz_mat

        def dense(rows):
            a = fmpz_mat(len(rows), len(rows))
            for i, row in enumerate(rows):
                for j, v in row.items():
                    a[i, j] = v
            return a

        m = -dense(c) * dense(d)
        return [int(v) for v in reversed(m.charpoly().coeffs())]
    m = [{j: -v for j, v in row.items()} for row in product(c, d)]
    return charpoly(m)


def evaluate(p, num, den):
    """Sign-preserving homogeneous evaluation at num/den, den positive."""
    v = p[0]
    scale = 1
    for a in p[1:]:
        scale *= den
        v = v*num + a*scale
    return v


def check(n, use_flint):
    p = polynomial(n, use_flint)
    if len(p) != 2**n + 1 or p[0] != 1:
        raise ArithmeticError(f"n={n}: incorrect degree or leading coefficient")
    nz = [a for a in p if a]
    changes = sum((x > 0) != (y > 0) for x, y in zip(nz, nz[1:]))
    if changes != 1 or p[-1] >= 0:
        raise ArithmeticError(f"n={n}: one-root test inconclusive, {changes} changes")
    den = 10**8
    lo, hi = 0, den
    if evaluate(p, n+1, 1) < 0:
        raise ArithmeticError(f"n={n}: root exceeds one")
    while hi-lo > 1:
        mid = (lo + hi)//2
        if evaluate(p, (n+1)*mid, den) < 0:
            lo = mid
        else:
            hi = mid
    print(f"{n:2d} {len(p)-1:6d} {changes:4d}  {lo:9d} < 10^8 ε ≤ {hi:9d}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, default=7, help="largest free-bit count")
    parser.add_argument("--flint", action="store_true", help="use python-flint for larger matrices")
    args = parser.parse_args()
    if args.through < 0:
        parser.error("--through must be nonnegative")
    print(" n degree   Δ   unique positive root")
    for n in range(args.through + 1):
        check(n, args.flint)
