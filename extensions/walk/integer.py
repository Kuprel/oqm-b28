"""Check the power trial by evaluating it in one sufficiently large binary radix."""
import argparse
import hashlib
from flint import fmpz


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def charge(x, t, n):
    """Direct action of C_n(t) in the bit basis, with an empty left neighbour."""
    values = []
    d = 1 << n
    for i in range(d):
        parity = 1
        prev = 0
        total = 0
        for j in range(n):
            total += parity * (t + 2*prev) * x[i ^ (1 << j)]
            prev = (i >> j) & 1
            if prev:
                parity = -parity
        values.append(total + parity * (t + 2*prev)*x[i])
    return values


def iterate(n, m, bits):
    """Apply (8+6t+t²) N I - C_n(t)^2 at t = 2^bits, starting at the vacuum."""
    d, N = 1 << n, n + 1
    flips = [(3 << j) & (d-1) for j in range(n)]
    x = [fmpz(int(i == 0)) for i in range(d)]
    for _ in range(m):
        y = []
        for i in range(d):
            k = i.bit_count()
            a, b = (8*N - 4*k)*x[i], (6*N - 4*k)*x[i]
            for j, flip in enumerate(flips):
                u = x[i ^ flip]
                b += 2*u
                if j and i & (1 << (j-1)):
                    a += 4*u
            y.append(a + (b << bits))
        x = y
    return x


def paired(n, x, t):
    """Return the inner product with Gamma x and check divisibility by t."""
    d = 1 << n
    total = 0
    for i in range(d):
        parity = 1
        prev = 0
        v, u = 0, 0
        for j in range(n+1):
            value = parity*x[i ^ ((1 << j) & (d-1))]
            v += value
            u += prev*value
            prev = (i >> j) & 1
            if prev:
                parity = -parity
        rem, residue = divmod(2*u, t)
        require(not residue and v + rem > 0, "vacuum identity")
        total += v * (v + rem)
    return total


def direct(n, m, t):
    """Use the charge twice, with no expanded pair-flip formula."""
    d, N = 1 << n, n + 1
    x = [fmpz(int(i == 0)) for i in range(d)]
    y = charge(x, 1, n)
    def advance(v):
        z = charge(charge(v, t, n), t, n)
        return [N*(8+6*t+t*t)*a-b for a, b in zip(v, z)]
    for _ in range(m):
        x, y = advance(x), advance(y)
    v = charge(x, t, n)
    require(v == [t*u for u in y], "commutation identity")
    return sum((a-b)*c for a, b, c in zip(charge(x, 1, n), charge(x, 0, n), y))


def run(n):
    m, d, N = n*n, 1 << n, n + 1
    # Both columns before pairing have nonnegative coefficients. Each coordinate
    # sum is at most (20 N)^m by the row sums at t = 1.
    bound = fmpz(N)*d * fmpz(20*N)**(2*m)
    bits = (2*bound).bit_length()
    base = fmpz(1) << bits
    x = iterate(n, m, bits)
    value = paired(n, x, base)
    coefficients = []
    for j in range(2*m+1):
        value, digit = divmod(value, base)
        require(0 < digit <= bound, f"coefficient {j} at n={n}")
        coefficients.append(digit)
    require(value == 0, "degree")
    for t in (0, 1, -2):
        v = 0
        for digit in reversed(coefficients):
            v = v*t + digit
        require(v == direct(n, m, t), "direct comparison")
    digest = hashlib.sha256(("\n".join(map(str, coefficients)) + "\n").encode("ascii")).hexdigest()
    print(f"n={n} sites={N} steps={m} degree={2*m} radix_bits={bits} "
          f"positive={len(coefficients)} sha256={digest}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--first", type=int, default=0)
    parser.add_argument("--last", type=int, default=9)
    args = parser.parse_args()
    require(0 <= args.first <= args.last, "sizes")
    for n in range(args.first, args.last+1):
        run(n)
