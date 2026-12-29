"""Prepare a Gram factor for an extrapolated pair of packed spin matrices."""
import argparse
from pathlib import Path
import sys


def build(root, out, fast):
    sys.path.insert(0, str(root / 'checks/spin'))
    import block
    import fit
    k = 3
    m, den, ends, u, s, bs = block.read(root / 'checks/spin/block_46010.txt.gz')
    block.require((m, den, tuple(ends)) == (13, 100000, (46001,46010)), 'header')
    for matrix in (u, s):
        for row in matrix:
            row[:] = [8*k*v for v in row]
    lo, b = bs
    # This matrix need not pass a test at 0.46001. It sets the boundary
    # term at the new point through the affine combination below.
    import gzip
    import struct
    with gzip.open(Path(__file__).with_name("correction.gz"), "rb") as f:
        order = len(lo)
        for i in range(order):
            row = struct.unpack("<"+"q"*(order-i), f.read(8*(order-i)))
            for j, v in enumerate(row, i):
                lo[i][j] = lo[j][i] = b[i][j] + 1*(lo[i][j] - b[i][j]) - k*v
        block.require(f.read(1) == b"", "trailing corrections")
    out.parent.mkdir(parents=True, exist_ok=True)
    fit.write(out.parent/"virtual.bin", ([8*v for v in row] for row in lo))
    for a, r in zip(lo, b):
        r[:] = [8*((k+1)*v - w) for v, w in zip(r, a)]
    del lo, bs
    # Scale the entire matrix by another k to express the boundary in
    # integers. Every entry is divisible by k due to the denominator.
    h = block.reduced(u, s, b, k*den, k*ends[1] + 1*(ends[1]-ends[0]))
    del u, s, b
    for row in h:
        row[:] = [v//k for v in row]
    # We now have (k+1) times the right matrix minus the auxiliary matrix.
    fit.SCALE = (38*fit.SCALE+k-1)//k
    fit.RESERVE = (k*fit.RESERVE+37)//38
    print('Scale', fit.SCALE, 'reserve', fit.RESERVE, flush=True)
    # A floor on the diagonal gives a nonnegative residual below
    # four times the field tolerance. Every off-diagonal residual is
    # at most half a pivot. Lean checks each packed row separately.
    from math import isqrt
    limit = fit.TOL
    largest = 0

    def pivot(n):
        nonlocal largest
        z = isqrt(n)
        largest = max(largest, n - z*z)
        block.require(z < 2*limit and largest < 4*limit, 'diagonal rounding')
        return z

    fit.TOL = 4*limit
    fit.isqrt = pivot
    g = list((fit.optimized if fast else fit.gram)(h, k * den))
    print("Largest absolute diagonal error", largest, flush=True)
    del h
    out.parent.mkdir(parents=True, exist_ok=True)
    fit.write(out, zip(*g))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('root', type=Path)
    parser.add_argument('out', type=Path)
    parser.add_argument('--pure', action='store_true')
    args = parser.parse_args()
    build(args.root, args.out, not args.pure)
