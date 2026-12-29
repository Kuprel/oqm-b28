"""Prepare the two exact Gram factors and the common 15-site witness."""
import argparse
from math import isqrt
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
MULTIPLIER = 104


def build(root, work, part, fast=True):
    sys.path.insert(0, str(root / 'checks/spin'))
    import block
    import fit
    m, den, ends, u, s, bs = block.read(HERE / 'block.txt.gz')
    block.require((m,den,ends) == (13,1000000,(460130,460135)), 'wrong input')
    d = len(u)
    out = work / 'data460135'
    out.mkdir(exist_ok=True, parents=True)
    for matrix in (u, s):
        for row in matrix:
            row[:] = [MULTIPLIER*v for v in row]
    del matrix
    if part == 'witness':
        del bs
        w = block.extend(s, 1)
        for a, b in zip(w, u):
            for i in range(d):
                a[i] += b[i]
        fit.write(out / 'd.bin', w)
        fit.write(out / 's.bin', s)
        return
    if part == 'lo':
        b, den, t = bs[0], 100000, 46013
        name = 'loG.bin'
    elif part == 'hi':
        b, den, t = bs[1], 200000, 92027
        out = work / 'data'
        out.mkdir(exist_ok=True, parents=True)
        # The left boundary is used at 46013. The virtual boundary
        # at 46012 is chosen so that 3*B(46013)-B(46012) = 2*B(right).
        fit.write(out/'virtual.bin', ([MULTIPLIER*(3*x-2*y) for x,y in zip(a,z)]
                                     for a,z in zip(bs[0],bs[1])))
        fit.SCALE = 1 << 55
        fit.RESERVE = 1 << 28
        name = 'extrapolated.bin'
    else:
        raise ValueError(part)
    del bs
    for row in b:
        row[:] = [MULTIPLIER*v for v in row]
    if part == 'lo':
        fit.write(out/'loB.bin', b)
    h = block.reduced(u, s, b, den, t)
    del u, s, b
    largest = 0

    def pivot(n):
        nonlocal largest
        z = isqrt(n)
        z += int(n-z*z > z)
        largest = max(largest, abs(n-z*z))
        block.require(largest <= fit.TOL, 'diagonal rounding out of range')
        return z

    fit.isqrt = pivot
    print('Scale', fit.SCALE, 'reserve', fit.RESERVE, flush=True)
    g = list((fit.optimized if fast else fit.gram)(h, den))
    print('Largest absolute diagonal residual', largest, flush=True)
    del h
    fit.write(out/name, zip(*g))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('root', type=Path)
    parser.add_argument('work', type=Path)
    parser.add_argument('part', choices=('lo','hi','witness'))
    parser.add_argument('--pure', action='store_true')
    args = parser.parse_args()
    build(args.root, args.work, args.part, not args.pure)
