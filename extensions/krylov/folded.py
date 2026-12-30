"""Check the sign pattern and isolate each positive root by integer intervals."""
from pathlib import Path
import argparse, subprocess, sys, hashlib
if hasattr(sys, 'set_int_max_str_digits'):
    sys.set_int_max_str_digits(0)


def sign_at(c, t, den):
    # Enclose the Horner value at t/den in an integer interval.
    # Scale once by 2^64 to reduce the effect of outward rounding.
    assert t >= 0 and den > 0
    lo = hi = 0
    for a in reversed(c):
        x = a << 64
        lo = x + lo*t//den
        hi = x - ((-hi*t)//den)
    if hi < 0:
        return -1
    if lo > 0:
        return 1
    if lo == hi == 0:
        return 0
    raise ArithmeticError('Increase the precision of the sign test.')


def check(path, n):
    d = 1 << (n-1)
    out = subprocess.check_output([str(path), str(n)])
    c = list(map(int, out.splitlines()))
    if len(c) != d+1 or c[-1] != (n+1)**(d//2) or c[0] >= 0:
        raise ArithmeticError('Wrong degree or leading or constant coefficient.')
    j = next(i for i,v in enumerate(c) if v > 0)
    if any(v < 0 for v in c[j:]):
        raise ArithmeticError('More than one sign change.')
    den = 10**12
    a,b = 0,den
    if sign_at(c, b, den) < 0:
        raise ArithmeticError('Root above the search interval.')
    while b-a > 1:
        t = (a+b)//2
        if sign_at(c, t, den) < 0:
            a = t
        else:
            b = t
    if not (sign_at(c,a,den) < 0 <= sign_at(c,b,den)):
        raise ArithmeticError('Root outside enclosure.')
    print(f'n={n} degree={d} changes=1 first_positive={j} {a} < 10^12 epsilon <= {b}',flush=True)
    print('Full polynomial SHA-256', hashlib.sha256(out).hexdigest(), flush=True)
    return c


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('program', type=Path)
    parser.add_argument('sizes', type=int, nargs='+')
    parser.add_argument('--compare',type=Path,help='directory containing factor.py')
    args = parser.parse_args()
    for n in args.sizes:
        c=check(args.program.resolve(),n)
        if args.compare:
            sys.path.insert(0,str(args.compare.resolve()))
            sys.path.insert(0,str(args.compare.resolve().parent))
            from factor import factor
            from flint import fmpz_mat
            m,g=factor(n,1)
            v=list(map(int,fmpz_mat(((-g)@m).tolist()).charpoly().coeffs()))
            d=1<<(n-1)
            if any(y*(n+1)**(d//2) != z*(n+1)**i for i,(y,z) in enumerate(zip(c,v))):
                raise ArithmeticError('Independent coefficients differ.')
            print('All coefficients agree with factor.py',flush=True)
