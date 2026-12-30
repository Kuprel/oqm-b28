"""Independent small-size restriction using explicit Walsh vectors."""
from pathlib import Path
import sys
import numpy as np
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'roots'))
from finite import charge


def character(m):
    """The unnormalized matrix of (-1)^(sum x_i y_j for i+j >= m-1)."""
    r = range(1 << m)
    key = [sum(((x >> i).bit_count() & 1) << (m-1-i) for i in range(m)) for x in r]
    return np.array([[1-2*((k & y).bit_count() & 1) for y in r] for k in key],
                    dtype=np.int64)


def factor(n, sign):
    if not (2 <= n <= 10 and n % 2 == 0 and sign in (-1, 1)):
        raise ValueError('expected even n from 2 to 10 and either sign')
    # Each column lives on one or two values of the first half.
    m = n // 2
    s = 1 << m
    d = s * s // 2
    h = character(m)
    v = np.zeros((s, s, d), dtype=np.int64)
    k = 0
    for x in range(s):
        for y in range(x, s):
            z = sign * (1 - 2 * ((x.bit_count() * y.bit_count()) & 1))
            if x == y and z != 1:
                continue
            v[x, :, k] = h[:, y]
            if x != y:
                v[y, :, k] = z * h[:, x]
            k += 1
    v = v.reshape(2*d, d)
    if k != d or not np.array_equal(character(n) @ v, (sign*s) * v):
        raise ArithmeticError('invalid character subspace')
    vt = v.T.copy()
    gram = vt @ v
    norm = gram.diagonal().copy()
    if min(norm) <= 0 or not np.array_equal(gram, np.diag(norm)):
        raise ArithmeticError('basis is not orthogonal')

    def restrict(t):
        image = np.zeros_like(v)
        for i, row in enumerate(charge(n,t)):
            for j, c in row.items():
                image[i] += c * v[j]
        mat = (vt @ image) // norm[:,None]
        if not np.array_equal(v @ mat, image):
            raise ArithmeticError('basis does not intertwine the charge')
        return mat

    base = restrict(0)
    return base, restrict(1) - base
