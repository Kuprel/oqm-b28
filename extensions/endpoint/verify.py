"""Check singleton fractions using the full configuration set without packing."""

from pathlib import Path
import sys


def check(n, expected):
    bits = [1 << i for i in range(n)]
    flips = [bits[(i+1) % n] | bits[(i+2) % n] for i in range(n)]
    odd = [x for x in range(1 << n) if x.bit_count() % 2]
    size = 1 << (n-1)
    if len(odd) != size:
        raise ArithmeticError("count of odd configurations")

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
    for k in range(even+2):
        if k >= even:
            p = total(free, odd)
            d = total(one, bits)
            if len(p) != len(d) or len(p) != k+1 or min(p) <= 0:
                raise ArithmeticError((n,k,"support"))
            if size*d[-1] != n*p[-1]:
                raise ArithmeticError((n,k,"top degree"))
            for j in range(k):
                if d[j]*p[j+1] >= d[j+1]*p[j]:
                    raise ArithmeticError((n,k,j,"endpoint fraction"))
                tests += 1
        free = advance(free)
        one = advance(one)
    terminal = total(free, odd)[-1] % 1000000007
    width = (size*(4*n)**(even+2)).bit_length()
    def representative(x):
        mask = (1 << n) - 1
        return min(((x >> j) | (x << (n-j))) & mask for j in range(n))

    orbits = len({representative(x) for x in odd})
    result = (f"N={n} orbits={orbits} even={even} strict={tests} bits={width} "
              f"last_mod_1000000007={terminal}")
    if result != expected:
        raise ArithmeticError((result,expected))
    print(result,flush=True)


if __name__ == "__main__":
    with Path(sys.argv[1]).open() as src:
        for n in range(3,10):
            check(n,next(src).strip())
