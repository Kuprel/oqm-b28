"""Check the coefficient signs by exact interpolation over the integers."""
from __future__ import annotations
import argparse
import hashlib
from flint import fmpz_mat, fmpz_poly


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def charge(n, t):
    """Low bit first. The last term is diagonal."""
    d = 1 << n
    a = fmpz_mat(d, d)
    for x in range(d):
        parity = 1
        prev = 0
        for j in range(n):
            a[x, x ^ (1 << j)] = parity * (t + 2 * prev)
            prev = (x >> j) & 1
            if prev:
                parity = -parity
        a[x, x] = parity * (t + 2 * prev)
    return a


def interpolate(values, first):
    """Interpolate at first, first+1, ... using forward differences."""
    result = fmpz_poly([])
    basis = fmpz_poly([1])
    factorial = 1
    for i in range(len(values)):
        c, remainder = divmod(values[0], factorial)
        require(not remainder, "nonintegral coefficient")
        result += c * basis
        values = [v - u for u, v in zip(values, values[1:])]
        factorial *= i + 1
        basis *= fmpz_poly([-first - i, 1])
    return result


def pencil(n):
    """Return det(z I + C(t)^2) through z^(n+1), with coefficients in Z[t]."""
    d, m = 1 << n, n + 1
    first = -(d // 2)
    vals = [charge(n, t).charpoly().coeffs()[:2*m+1]
            for t in range(first, first+d+1)]
    f = [interpolate(col, first) for col in zip(*vals)]
    for j, p in enumerate(f):
        require(p.degree() <= d - j, "degree of characteristic coefficient")
    zero = fmpz_poly([])
    coeffs = []
    for k in range(m + 1):
        p = zero
        for i in range(max(0, 2*k-d), min(2*k, d)+1):
            q = f[i] * f[2*k-i]
            p = p + q if (i+k) % 2 == 0 else p - q
        require(p.degree() <= 2*(d-k), "degree of squared characteristic coefficient")
        coeffs.append(p)
    a = charge(n, first+d+1)
    ref = (-(a*a)).charpoly()
    for j, p in enumerate(coeffs):
        require(p(first+d+1) == ref[j], "fresh evaluation of squared characteristic polynomial")
    return coeffs


def locate(f):
    """Two strictly signed dyadic endpoints for the unique positive root."""
    den = 1 << 24
    def value(x):
        result, power = 0, 1
        for a in reversed(f.coeffs()):
            result = result * x + a * power
            power *= den
        return result
    low, high = 0, den+1
    while high - low > 1:
        mid = (low+high)//2
        mid_value = value(mid)
        if mid_value < 0:
            low = mid
        elif mid_value > 0:
            high = mid
        else:
            low, high = mid-1, mid+1
            break
    require(value(low) < 0 < value(high), "bracket")
    return low, high


def signs(n):
    m = n + 1
    p = pencil(n)
    # Newton identities with the denominator cleared at each step.
    powers = [fmpz_poly([1])]
    for _ in range(m):
        powers.append(powers[-1] * p[0])
    moments = [None]
    for j in range(1, m+1):
        a = (-1)**(j-1) * j * p[j] * powers[j-1]
        for i in range(1, j):
            a += (-1)**(i-1) * p[i] * moments[j-i] * powers[i-1]
        moments.append(a)
    u, v = moments[-1], powers[-1]
    f = (1 << n) * v - u
    require(f.degree() == (1 << (n+1)) * m, "degree")
    first = next(i for i, c in enumerate(f.coeffs()) if c > 0)
    require(f[0] < 0 and all(c >= 0 for c in f.coeffs()[first:]), "unexpected sign pattern")
    # Independent check at two parameters from the adjugate expression.
    for t in (1, -2):
        a = charge(n, t)
        det = a.det()
        require(det != 0, "choose another direct check")
        adj = (a.inv() * int(det))
        b = adj**m
        z = sum(x*x for x in b.entries())
        require(z == u(t) and v(t) == det**(2*m), "adjugate identity")
    digest = hashlib.sha256(("\n".join(map(str, f.coeffs())) + "\n").encode("ascii")).hexdigest()
    low, high = locate(f)
    print(f"n={n} sites={m} degree={f.degree()} split={first} "
          f"low={low} high={high} sha256={digest}", flush=True)
    return low, high


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--first", type=int, default=0)
    parser.add_argument("--last", type=int, default=8)
    args = parser.parse_args()
    require(0 <= args.first <= args.last, "invalid lengths")
    previous = None
    for n in range(args.first, args.last + 1):
        low, high = signs(n)
        if previous is not None:
            require(0 < high < previous <= 1 << 24, "separation")
        previous = low


if __name__ == "__main__":
    main()
