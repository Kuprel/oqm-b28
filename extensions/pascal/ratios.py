"""Integer log-concavity checks for the two counting measures at k=N^2."""

from math import comb
from pathlib import Path
import sys


def require(condition, *args):
    if not condition:
        raise ValueError(args)


def transform(row, forward):
    # Apply triangular sweeps to add or remove optional markings of A.
    result = row.copy()
    k = len(row) - 1
    for size in (range(k, 0, -1) if forward else range(1, k + 1)):
        if forward:
            for j in range(1, size + 1):
                result[j] += result[j - 1]
        else:
            for j in range(size, 0, -1):
                result[j] -= result[j - 1]
    return result


def direct(n, k):
    # Explicit odd configurations, no symmetry or polynomial transform.
    moves = {}
    for x in range(1 << n):
        if x.bit_count() % 2 == 1:
            row = []
            for i in range(n):
                y = x ^ (1 << ((i + 1) % n)) ^ (1 << ((i + 2) % n))
                if x >> i & 1:
                    row.append((0, y))
                else:
                    row.extend([(0, x), (1, x), (1, y)])
            moves[x] = row
    table = {x: [1] for x in moves}
    for i in range(k):
        nxt = {x: [0] * (i + 2) for x in moves}
        for x, row in moves.items():
            for shift, y in row:
                for j, count in enumerate(table[y]):
                    nxt[x][j + shift] += count
        table = nxt
    return list(map(sum, zip(*table.values())))


def test(n, k, counts, reset):
    # Let r_j denote the ratio of normalized coefficients at j and j-1.
    # Prove by cross multiplication that 1 - r_{j+1}/r_j > c*N/k^2.
    num, den = (3, 1) if reset else (9, 10)
    best, lo, hi = None, 2, 1
    for j in range(1, k):
        lhs = counts[j - 1] * counts[j + 1] * (j + 1)
        rhs = counts[j] ** 2 * j
        if reset:
            lhs *= k + j - 1
            rhs *= k + j
        else:
            lhs *= 2 * k - j + 1
            rhs *= 2 * k - j
        gap = rhs - lhs
        require(gap * den * k**2 > rhs * num * n, n, j, reset)
        if gap * hi < lo * rhs:
            best, lo, hi = j, gap, rhs
    return best


def check(path):
    total = prefix = last = 0
    for n, line in enumerate(path.read_text().splitlines(), 3):
        size, *counts = map(int, line.split())
        k = n * n
        require(size == n and len(counts) == k + 1 and min(counts) > 0, n)
        g = transform(counts, False)
        require(min(g) > 0 and g[0] == 2**(n - 1) * n**k, n)
        require(g[1] == k * g[0] and counts[1] == 2 * k * g[0], n)
        require(transform(g, True) == counts, n, "inverse")
        for x in (1, 3):
            require(sum(a * x**j for j, a in enumerate(counts)) ==
                    sum(a * x**j * (1 + x)**(k - j) for j, a in enumerate(g)), n)
        if n <= 8:
            require(direct(n, k) == g, n, "direct")
        for j in range(2, k + 1):
            require(g[j] < g[0] * comb(k + j - 1, j), n, j, "cap")
            require(j * g[j] < (k + j - 1) * g[j - 1], n, j, "adjacent")
        a, b = test(n, k, g, True), test(n, k, counts, False)
        cut = 2 * k // 23
        total += k - 1
        prefix += max(cut - 1, 0)
        print(f"N={n} k={k} cutoff={cut} checks_per_row={k-1} "
              f"least_relative_drop_at_reset={a} least_relative_drop_at_mark={b}")
        last = n
    require(last >= 3, "empty input")
    print(f"N=3..{last} strict_reset={total} strict_mark={total} "
          f"strict_reset_through_cutoff={prefix} direct=3..{min(last, 8)}")


if __name__ == "__main__":
    default = Path(__file__).resolve().parents[1] / "pathgap/records/counts.txt"
    check(Path(sys.argv[1]) if len(sys.argv) > 1 else default)
