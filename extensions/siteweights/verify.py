"""Independent full-size integer determinants, using python-flint 0.9."""
import argparse
from collections import defaultdict
from pathlib import Path
import struct

from flint import fmpz_mat

PRIMES = (536870909, 536870879, 536870869, 536870849, 536870839)
DIGITS = struct.Struct("=iiiii")


def simplex(d, n):
    if not n:
        yield ()
        return
    for i in range(d + 1):
        for k in simplex(d - i, n - 1):
            yield (i,) + k


def determinant(g):
    n = len(g) - 1
    size = 1 << n
    matrix = fmpz_mat(size, size)
    for x in range(size):
        prefix, last = 1, 0
        for j, field in enumerate(g):
            y = x ^ ((1 << j) % size)
            matrix[x, y] = prefix * (field - last)
            last = 1 - 2 * ((x >> j) & 1)
            prefix *= last
    return int(matrix.det())


def interpolate(n):
    d = 1 << (n - 1)
    shift = tuple(int(0 < j < n) for j in range(n + 1))
    table = {k: determinant([a+b for a, b in zip(k, shift)])
             for k in simplex(d, n + 1)}
    for collect in (False, True):
        for j, b in enumerate(shift):
            nodes = [(i + b)**2 - b for i in range(d + 1)]
            for k in table:
                if k[j]:
                    continue
                r = d - sum(k)
                keys = [k[:j] + (i,) + k[j+1:] for i in range(r+1)]
                val = [table[z] for z in keys]
                if not collect:
                    for t in range(1, r + 1):
                        for i in range(r, t - 1, -1):
                            val[i], rem = divmod(val[i] - val[i-1], nodes[i] - nodes[i-t])
                            assert rem == 0
                else:
                    for t in reversed(range(r)):
                        for i in range(t, r):
                            val[i] -= nodes[t] * val[i+1]
                table.update(zip(keys, val))
    return table


def stream(path, n):
    d = 1 << (n - 1)
    with path.open("rb") as f:
        for rev in simplex(d, n + 1):
            a, b, c, e, h = DIGITS.unpack(f.read(DIGITS.size))
            p, q, r, s, _ = PRIMES
            yield rev[::-1], a + p * (b + q * (c + r * (e + s*h)))
        assert not f.read(1)


def check_cross(n, table, mode):
    def degree(k):
        return sum(k) + mode * (k[0] + k[-1])
    neg = [(k, degree(k), -v) for k, v in table.items() if v < 0]
    m = max(t for _, t, _ in neg)
    assert {t for _, t, _ in neg} == set(range(m+1))
    assert any(degree(k) > m and c > 0 for k, c in table.items())
    total = defaultdict(int)
    for k, v in table.items():
        i = degree(k)
        if v <= 0 or i > m:
            continue
        for a, j, b in neg:
            if i == j:
                continue
            w = tuple(x+y for x, y in zip(k, a))
            total[min(i,j), max(i,j), w] += (v*b if i > j else -v*b)
    assert all(c >= 0 for c in total.values())
    print("cross", n, mode, "nonempty", len(total), "negative", 0)


def check_six(path):
    # Three off-grid tests without the Schur reduction or interpolation.
    samples = [(-1, 3, -2, 5, -7, 4, 6), (2, 3, 3, 3, 3, 3, 2),
               (3, 0, 4, 0, -5, 0, 1)]
    tables = []
    for g in samples:
        xs = [b*b - int(0 < j < 6) for j, b in enumerate(g)]
        tables.append([[x**i for i in range(33)] for x in xs])
    sums = [0] * len(samples)
    for (a,b,c,d,e,f,h), v in stream(path, 6):
        for j, powers in enumerate(tables):
            x0,x1,x2,x3,x4,x5,x6 = powers
            sums[j] += v*x0[a]*x1[b]*x2[c]*x3[d]*x4[e]*x5[f]*x6[h]
    for g, val in zip(samples, sums):
        assert val == determinant(g)
        print("evaluation", g, val)


def main():
    if not __debug__:
        raise SystemExit("Enable assertions.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="folder containing digitsN.bin")
    parser.add_argument("sizes", type=int, choices=range(2,7), nargs="+")
    args = parser.parse_args()
    for n in args.sizes:
        path = args.directory / f"digits{n}.bin"
        if n == 6:
            check_six(path)
        else:
            table = interpolate(n)
            assert table == dict(stream(path, n))
            print("matched", n, "coefficients", len(table))
            for mode in (0, 1):
                check_cross(n, table, mode)


if __name__ == "__main__":
    main()
