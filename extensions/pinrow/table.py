"""Exact integer comparisons for PinRowTest. Run from any directory with Python 3.10+."""


def edges(n):
    mask = (1 << n) - 1
    for x in range(mask + 1):
        a = [x ^ ((6 << j) & mask) for j in range(n) if x & (1 << j)]
        b = [x ^ ((3 << j) & mask) for j in range(n)]
        yield 4 * (n - x.bit_count()), a, b


def row(n, maximum):
    # The column sum of W(1) is at most 1+10n. This bounds the
    # sum over endpoints and all mark counts, so carries are impossible.
    width = pow(1 + 10 * n, maximum).bit_length()
    mask = (1 << width) - 1
    neighbors = list(edges(n))
    vector = [1] + [0] * ((1 << n) - 1)
    for k in range(1, maximum + 1):
        vector = [
            (w+1)*v + 4*sum(vector[j] for j in a)
            + ((w*v + 2*sum(vector[j] for j in b)) << width)
            for v, (w, a, b) in zip(vector, neighbors)
        ]
        c, q = vector[0], sum(vector[1 << j] for j in range(n))
        home, away = c & mask, q & mask
        if home != (1+4*n)**k or away:
            raise ArithmeticError((n, k, "initial column"))
        for j in range(k):
            c >>= width
            q >>= width
            following, singles = c & mask, q & mask
            if not following or away*following >= home*singles:
                raise ArithmeticError((n, k, j, "comparison"))
            home, away = following, singles
        if c > mask or q > mask:
            raise ArithmeticError((n, k, "degree"))
        yield k


def main():
    # The comparison fails at n=1, k=2, j=1. Test n >= 2 separately.
    total = 0
    maximum = 108
    for n in range(2, 13):
        count = sum(row(n, maximum))
        print(f"n={n}  k=1..{maximum}  strict={count}", flush=True)
        total += count
    print(f"Strict adjacent comparisons {total}")


if __name__ == "__main__":
    main()
