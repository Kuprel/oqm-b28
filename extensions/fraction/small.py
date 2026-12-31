"""Check every short row using the complete configuration set without packing.

Run from the project root. The optional argument is the output of
packed --chart 3 4 5 6 7 8 9 (more sizes may follow).
"""

from pathlib import Path
import sys


def test(n, expected, chart):
    bits = [1 << i for i in range(n)]
    flips = [bits[(i+1) % n] | bits[(i+2) % n] for i in range(n)]
    odd = [x for x in range(1 << n) if x.bit_count() % 2]
    size = 1 << (n-1)

    def advance(src):
        dest = {x: [0]*(len(src[x])+1) for x in odd}
        for x, row in src.items():
            for mask, pair in zip(bits, flips):
                y = x ^ pair
                plain = dest[y] if mask & x else dest[x]
                for j, value in enumerate(row):
                    plain[j] += value
                    dest[y][j+1] += value
                    if not mask & x:
                        dest[x][j+1] += 2*value
        return dest

    def total(rows, states):
        return list(map(sum, zip(*(rows[x] for x in states))))

    free = {x: [1] for x in odd}
    one = {x: [int(x in bits)] for x in odd}
    even = n*n + n%2
    tests = 0
    for k in range(even+1):
        p, d = total(free, odd), total(one, bits)
        if len(p) != len(d) or len(p) != k+1 or min(p+d) <= 0:
            raise ArithmeticError((n,k,"support"))
        if size*d[-1] != n*p[-1]:
            raise ArithmeticError((n,k,"top degree"))
        for j in range(k):
            if d[j]*p[j+1] >= d[j+1]*p[j]:
                raise ArithmeticError((n,k,j,"endpoint fraction"))
            if k <= n*n:
                tests += 1
        if k == even and chart is not None:
            for j, (c, v) in enumerate(zip(p, d, strict=True)):
                if list(map(int,next(chart).split())) != [n, k, j, c, v]:
                    raise ArithmeticError((n,k,j,"coefficient mismatch"))
        if k == n*n+1:
            terminal = p[-1]
        if k == n*n and n%2 == 0:
            terminal = total(advance(free), odd)[-1]
        if k < even:
            free, one = advance(free), advance(one)
    result = (f"N={n} lengths={n*n} ratios={tests} "
              f"last_mod_1000000007={terminal % 1000000007}")
    if result != expected:
        raise ArithmeticError((result,expected))
    print(result,flush=True)


if __name__ == "__main__":
    record = Path(__file__).resolve().parent / "records" / "ratios.log"
    chart = iter(Path(sys.argv[1]).read_text().splitlines()) if len(sys.argv)>1 else None
    with record.open() as src:
        for n in range(3,10):
            test(n, next(src).strip(), chart)
