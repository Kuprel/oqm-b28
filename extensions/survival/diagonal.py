"""An exact 11-site obstruction to entrywise order after scaling by t^2.

This calculation does not enter the marked path comparison.
Python 3.10+, standard library only.
"""

from fractions import Fraction


def diagonal(t):
    n = 11
    last = (1 << n) - 1

    def rep(x):
        return min(((x << j) & last) | (x >> (n-j)) for j in range(n))

    words = [x for x in range(last+1) if x.bit_count() % 2 and rep(x) == x]
    index = {x: i for i, x in enumerate(words)}
    m = len(words)
    if m != 94 or words[-1] != last:
        raise ValueError("rotation representatives")
    a, b = t.numerator, t.denominator
    # In the basis of functions constant on rotation orbits, M = b^2 H.
    matrix = [[0]*m for _ in range(m)]
    for i, x in enumerate(words):
        matrix[i][i] = n*a*a + 4*x.bit_count()*b*(a+b)
        for j in range(n):
            y = x ^ (1 << ((j+1) % n)) ^ (1 << ((j+2) % n))
            matrix[i][index[rep(y)]] -= 2*b*(a+2*b*((x >> j) & 1))
    # Fraction-free elimination gives the leading principal determinants.
    prev = 1
    for j in range(m-1):
        pivot = matrix[j][j]
        if pivot <= 0:
            raise ArithmeticError("nonpositive leading minor")
        for i in range(j+1, m):
            for k in range(j+1, m):
                numerator = pivot * matrix[i][k] - matrix[i][j] * matrix[j][k]
                matrix[i][k], rem = divmod(numerator, prev)
                if rem:
                    raise ArithmeticError("inexact division")
        prev = pivot
    if matrix[-1][-1] <= 0:
        raise ArithmeticError("nonpositive determinant")
    return Fraction(n*a*a*prev, matrix[-1][-1])


if __name__ == "__main__":
    low = diagonal(Fraction(3, 20))
    high = diagonal(Fraction(4, 25))
    if not (10536 < 10**6*low < 10537 < 10626 < 10**6*high < 10627):
        raise ArithmeticError("brackets failed")
    print("N=11, all occupied, t=3/20: (10536,10537)/1000000")
    print("N=11, all occupied, t=4/25: (10626,10627)/1000000")
