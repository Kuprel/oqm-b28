"""Check the rotation calculation against full configuration counts."""

import math
import re
import sys
from pathlib import Path


def check(n):
    stop = n**2
    mask = [(1 << ((j+1) % n)) | (1 << ((j+2) % n)) for j in range(n)]
    paths = {x: [1] for x in range(1 << n) if x.bit_count() % 2}
    for k in range(1, stop+1):
        new = {}
        for x, v in paths.items():
            w = [0]*(k+1)
            for i, pair in enumerate(mask):
                u = paths[x ^ pair]
                for j, amount in enumerate(u):
                    w[j+1] += amount
                    if x & (1 << i):
                        w[j] += amount
                    else:
                        w[j] += v[j]
                        w[j+1] += 2*v[j]
            new[x] = w
        paths = new
        coeff = list(map(sum, zip(*paths.values())))
        if coeff[0] != 2**(n-1)*n**k:
            raise ArithmeticError((n,k,"ordinary"))
        for j in range(k):
            gain = (2*k-j)*coeff[j] - (j+1)*coeff[j+1]
            if (j == 0 and gain != 0) or (j > 0 and gain <= 0):
                raise ArithmeticError((n,k,j))
    signs = [8**n*c-n**stop*math.comb(2*stop,j) for j,c in enumerate(coeff)]
    split = max(j for j,e in enumerate(signs) if e > 0)
    if min(signs[:split+1]) < 0:
        raise ArithmeticError((n,"signs"))
    return split, coeff[-1] % 1000000007


def main(log):
    lines = Path(log).read_text().splitlines()
    for n in range(3, 10):
        pattern = rf"N={n} .* split=([0-9]+) last_mod_1000000007=([0-9]+)"
        matches = [re.fullmatch(pattern, s) for s in lines]
        only, = [m for m in matches if m]
        if check(n) != tuple(map(int, only.groups())):
            raise ValueError((n,"mismatch"))
    print("Matched full counts at N=3 through 9 for all inequalities, splits and final residues.")


if __name__ == "__main__":
    main(sys.argv[1])
