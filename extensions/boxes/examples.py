"""Verify transcript shapes and repeat the small cases without orbit reduction or packing."""

from collections import Counter
from math import comb, gcd
from pathlib import Path

MOD = 1000000007
HERE = Path(__file__).resolve().parent


def shape(n, mode):
    K = n*n*(1 + int(mode == "central"))
    return K, lambda k: k if mode == "all" else 2*(k + int(mode == "central"))//25


def check(condition):
    if not condition:
        raise ValueError("count check failed")


def odd_orbits(n):
    # A rotation through i sites has gcd(n,i) cycles of equal length.
    cycles = [gcd(n, i) for i in range(n)]
    return sum(2**(d-1) for d in cycles if (n//d) % 2)//n


def small(n, mode):
    K, width = shape(n, mode)
    size = width(K)
    edges = {}
    paths = Counter()
    for x in range(1 << n):
        if x.bit_count() % 2 == 0:
            continue
        paths[x, 0, 0] = 1
        edges[x] = []
        for index in range(n):
            a, b, c = (1 << ((index + h) % n) for h in range(3))
            edges[x].append((x ^ b ^ c if x & a else x, 0, 0))
            edges[x].append((x ^ a ^ b if x & a else x, 1, 0))
            if not x & a:
                edges[x].extend([(x, 0, 1), (x ^ a ^ b, 0, 1)])
    for k in range(1, K+1):
        new = Counter()
        for (x, i, j), count in paths.items():
            for y, a, b in edges[x]:
                if i+a <= size and j+b <= size:
                    new[y, i+a, j+b] += count
        paths = new
        row = Counter()
        for (x, i, j), count in paths.items():
            row[i, j] += count
        for i in range(width(k)+1):
            check(row[i, 0] == (1 << (n-1))*n**k*comb(k, i))
            for j in range(min(k-i, width(k))+1):
                v = row[i, j]
                check(v > 0 and v == row[j, i])
                if i and j:
                    check(i*v < (k+1-i)*row[i-1, j])
                    check(v*row[i-1, j-1] < row[i-1, j]*row[i, j-1])
    h = size//2
    return row[h, h] % MOD


def audit(mode, stop):
    lines = (HERE / "records" / (mode + ".txt")).read_text().splitlines()
    check(len(lines) == stop-2)
    count = 0
    for n, line in enumerate(lines, 3):
        K, width = shape(n, mode)
        L = width(K)
        total = sum(1 + min(k-i, width(k)) for k in range(1, K+1)
                    for i in range(width(k)+1))
        tests = total - sum(2*width(k)+1 for k in range(1, K+1))
        record = list(map(int, line.split()))
        tail = (pow(2, n-1, MOD) * pow(n, K, MOD) * comb(K, L)) % MOD
        check(len(record) == 9 and 0 <= record[-1] < MOD)
        check(record[:-1] == [n, K, L, odd_orbits(n), total, tests, tests, tail])
        if n <= 7:
            check(record[-1] == small(n, mode))
        count += tests
    print(mode, "through", stop, "sites,", count, "boxes, direct recount through 7 sites")


if __name__ == "__main__":
    audit("all", 14)
    audit("window", 17)
    audit("central", 16)
