"""Exact mixed profiles and word pairs for two fixed integer matrices."""
import argparse
import hashlib

from flint import fmpz_mat


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def charge(t, v):
    """Apply the signed charge in the recursive cube order of ProductMatrices."""
    if len(v) == 1:
        return [(t-1)*v[0]]
    half = len(v)//2
    a, b = v[:half], v[half:]
    lo = [x + t*y for x, y in zip(charge(t, a), b)]
    flip = b[half//2:] + b[:half//2]
    hi = [t*x - y - 2*z for x, y, z in zip(a, charge(t, b), flip)]
    return lo + hi


def moves(n, v):
    def point(t):
        h = 4*n + 1 + (4*n + 2)*t + (n+1)*t*t
        return [h*x-y for x, y in zip(v, charge(t, charge(t, v)))]
    a = point(0)
    return a, [y-x for x, y in zip(a, point(1))]


def gap(v):
    return [x-2*y-2*z for x, y, z in zip(charge(1, v), charge(0, v), v)]


def profile(n, depth, vacuum):
    rows = [vacuum]
    yield from rows
    for _ in range(depth):
        a, b = zip(*(moves(n, r) for r in rows))
        rows = [a[0]] + [[x+y for x, y in zip(v, w)]
                         for v, w in zip(a[1:], b)] + [b[-1]]
        yield from rows


def words(n, depth, vacuum):
    rows = [vacuum]
    for _ in range(depth):
        rows = [w for v in rows for w in moves(n, v)]
    yield from rows


def check(n, mode, depth):
    vacuum = [1] + [0]*((1 << n)-1)
    rows = list((profile if mode == "profile" else words)(n, depth, vacuum))
    size = len(rows)
    count = (depth+1)*(depth+2)//2 if mode == "profile" else 1 << depth
    require(size == count, "wrong row count")
    require(all(min(v) >= 0 and v[0] > 0 for v in rows), "column sign")
    g = fmpz_mat(rows) * fmpz_mat([gap(v) for v in rows]).transpose()
    require(g == g.transpose(), "symmetry")
    zeros = 0
    digest = hashlib.sha256()
    for c in g.entries():
        require(c >= 0, "negative entry")
        zeros += int(c == 0)
        digest.update(f"{c}\n".encode("ascii"))
    z = depth+1 if mode == "profile" else 1
    require(zeros == z*z, "unexpected number of zeros")
    print(f"n={n} sites={n+1} mode={mode} depth={depth} rows={size} "
          f"nonnegative={size*size} positive={size*size-zeros} "
          f"sha256={digest.hexdigest()}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--first", type=int, default=1)
    parser.add_argument("--last", type=int, default=8)
    parser.add_argument("--profile", type=int, default=20)
    parser.add_argument("--words", type=int, default=8)
    args = parser.parse_args()
    require(1 <= args.first <= args.last, "lengths")
    require(args.profile >= 0 and args.words >= 0, "depths")
    for n in range(args.first, args.last+1):
        check(n, "profile", args.profile)
        check(n, "words", args.words)
