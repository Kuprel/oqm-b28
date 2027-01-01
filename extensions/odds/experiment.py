"""Test the adjacent-index comparison of one walk by exact integer arithmetic."""

from argparse import ArgumentParser
from hashlib import sha256


def split(code, width, length):
    mask = (1 << width) - 1
    row = []
    for _ in range(length + 1):
        row.append(code & mask)
        code >>= width
    if code:
        raise ArithmeticError("unexpected coefficient")
    return row


def check(n, length):
    """Compare all adjacent ratios for all lengths from two through length."""
    size = 1 << n
    mask = size - 1
    singles = [1 << j for j in range(n)]
    ordinary = [(6 << j) & mask for j in range(n)]
    marked = [(3 << j) & mask for j in range(n)]
    # The maximum row sum at unit fugacity is at most 1+10*n.
    # Allow n+1 starting states. Packing uses disjoint blocks of width bits.
    bound = (n+1)*(1+10*n)**length
    width = bound.bit_length()

    def advance(v):
        out = []
        for x in range(size):
            vacant = n - x.bit_count()
            a = vacant * v[x]
            bits = x
            while bits:
                j = (bits & -bits).bit_length() - 1
                a += v[x ^ ordinary[j]]
                bits &= bits - 1
            b = 2 * vacant * v[x] + sum(v[x ^ f] for f in marked)
            out.append(v[x] + 4*a + (b << (width+1)))
        return out

    digest = sha256()
    v = [1] * size
    least = None
    tested = reversals = 0
    for k in range(1, length+1):
        v = advance(v)
        H = split(v[0], width, k)
        S = split(sum(v[b] for b in singles), width, k)
        if sum(H) + sum(S) > bound or min(H) <= 0:
            raise ArithmeticError("coefficient bound or positivity")
        if H[0] != (1+4*n)**k or S[0] != n*H[0]:
            raise ArithmeticError("unmarked walks")
        if H[1] != 6*n*k*(1+4*n)**(k-1) or (k == 1 and S[1] != n*(6*n-4)):
            raise ArithmeticError("one mark")
        digest.update((" ".join(map(str, H+S))+"\n").encode("ascii"))
        A = [H[i] + S[i] for i in range(k)]
        for i in range(k-1):
            delta = A[i+1]*H[i+1] - A[i]*H[i+2]
            if delta <= 0:
                raise ArithmeticError((n, k, i, delta))
            least = delta if least is None else min(least, delta)
            tested += 1
        # Recompute the integer width directly, including equality at either end.
        I = [i for i in range(k) if 9*k <= 100*i and 25*i <= 4*k]
        left = min((i for i in I if H[i+1] <= A[i]), default=0)
        right = max((i for i in I if A[i] <= H[i+1]), default=0)
        if any(H[i+1] <= A[i] for i in I):
            reversals += max(right-left, 0)
    if tested != length*(length-1)//2 or reversals:
        raise ArithmeticError("number of checks or a separated reversal")
    return tested, least, digest.hexdigest()


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("cases", nargs="*", default=["1:12", "4:18", "9:16"],
                        help="pairs n:L of free bits and maximum length")
    print("bits max_length strict_comparisons min_determinant row_sha256", flush=True)
    for case in parser.parse_args().cases:
        n, length = map(int, case.split(":"))
        if n < 1 or length < 2:
            raise ValueError(case)
        print(n, length, *check(n, length), flush=True)


if __name__ == "__main__":
    main()
