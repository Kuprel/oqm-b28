"""Compare free and singly occupied endpoint counts without orbit reduction."""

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
        dest = {}
        for x in odd:
            v = src[x]
            row = [0]*(len(v)+1)
            for mask, pair in zip(bits, flips):
                moves = src[x ^ pair]
                if mask & x:
                    for j, value in enumerate(moves):
                        row[j] += value
                        row[j+1] += value
                else:
                    for j, value in enumerate(v):
                        row[j] += value
                        row[j+1] += 2*value + moves[j]
            dest[x] = row
        return dest

    def total(rows, states):
        return list(map(sum, zip(*(rows[x] for x in states))))

    free = {x: [1] for x in odd}
    one = {x: [int(x in bits)] for x in odd}
    p = total(free, odd)
    tests = 0
    for k in range(n*n):
        d = total(one, bits)
        if k == 0 and (d != [n] or p != [size]):
            raise ArithmeticError((n,k,"base"))
        if k*d[0] > (d+[0])[1] or (k-1)*(d+[0])[1] > 2*(d+[0,0])[2]:
            raise ArithmeticError((n,k,"marking"))
        if (d+[0])[1] > 3*k*n**(k+1):
            raise ArithmeticError((n,k,"upper"))
        old = [0,0]+p+[0,0]
        free = advance(free)
        one = advance(one)
        p = total(free, odd)
        if p[0] != size*n**(k+1) or p[1] != 2*(k+1)*p[0]:
            raise ArithmeticError((n,k,"first coefficients"))
        for j, (lhs, rhs) in enumerate(zip(p+[0],[0,0]+d,strict=True)):
            if lhs + size*rhs != n*(old[j]+2*old[j+1]+old[j+2]):
                raise ArithmeticError((n,k,j,"balance"))
            tests += 1
        for j in range(1,min(3,k+1)+1):
            if (j+1)*(p+[0])[j+1] >= (2*(k+1)-j)*p[j]:
                raise ArithmeticError((n,k,j,"order"))
    if p != expected:
        raise ArithmeticError((n,"terminal free table"))
    print(f"N={n} length={n*n} balance_coefficients={tests} matched_terminal_row=1",flush=True)


def main(path):
    with Path(path).open() as src:
        for n in range(3,10):
            size,*counts = map(int,next(src).split())
            if size != n:
                raise ValueError("table order")
            check(n,counts)


if __name__ == "__main__":
    main(sys.argv[1])
