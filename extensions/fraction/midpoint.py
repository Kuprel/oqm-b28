"""Check every count used in the endpoint fraction plot, directly at both ends.

Pipe the output of packed --chart {3..15} into this script. For a quick
check, packed --chart 3 6 10 15 | python3 midpoint.py 3 6 10 15 is enough
for the four curves. Each row uses the same transfer matrix on the two
initial vectors, without deriving any singleton count from the return identity.
"""

import sys


def rotation_classes(n):
    words, orbit, sizes = [], {}, []
    for word in range((1 << n) - 1, 0, -1):
        if word in orbit or word.bit_count() % 2 != 1:
            continue
        x = word
        count = 0
        while True:
            orbit[x] = len(words)
            x = (x >> 1) | ((x & 1) << (n - 1))
            count += 1
            if x == word:
                break
        words.append(word)
        sizes.append(count)
    if sum(sizes) != 1 << (n-1):
        raise ArithmeticError("rotation classes")
    return words, orbit, sizes


def coefficients(n):
    words, orbit, sizes = rotation_classes(n)
    length = n*n + n % 2
    width = ((1 << (n-1)) * (4*n)**length).bit_length()
    mask = (1 << width) - 1
    pairs = [(1 << ((i+1) % n)) | (1 << ((i+2) % n)) for i in range(n)]
    rows = []
    for x in words:
        flips = [orbit[x ^ pair] for pair in pairs]
        controlled = [j for i, j in enumerate(flips) if (x >> i) & 1]
        rows.append((n - x.bit_count(), controlled, flips))

    def advance(old):
        result = []
        for i, (idle, controlled, flips) in enumerate(rows):
            stays = idle * old[i]
            ordinary = stays + sum(old[j] for j in controlled)
            marked = 2 * stays + sum(old[j] for j in flips)
            result.append(ordinary + (marked << width))
        return result

    def squared_norm(vector):
        for _ in range(length // 2):
            vector = advance(vector)
        # The full step matrix is symmetric. In the rotation quotient,
        # each component contributes once for every configuration it represents.
        total = sum(s * x * x for s, x in zip(sizes, vector, strict=True))
        result = []
        for _ in range(length+1):
            result.append(total & mask)
            total >>= width
        if total:
            raise ArithmeticError("degree")
        return result

    free = squared_norm([1] * len(words))
    single = squared_norm([int(x.bit_count() == 1) for x in words])
    for j, (c, d) in enumerate(zip(free, single, strict=True)):
        yield n, length, j, c, d


def verify(sizes, source):
    total = 0
    for n in sizes:
        if not 3 <= n <= 15:
            raise ValueError("supported sizes are 3 to 15")
        for row in coefficients(n):
            if row != tuple(map(int, next(source, "").split())):
                raise ArithmeticError("count mismatch", row[:3])
            total += 1
        print(f"N={n} pairs={n*n + n%2 + 1}", flush=True)
    if next(source, None) is not None:
        raise ValueError("unexpected data after last row")
    print(f"Verified {total} pairs at the midpoint.")


if __name__ == "__main__":
    verify(list(map(int, sys.argv[1:])) or range(3, 16), sys.stdin)
