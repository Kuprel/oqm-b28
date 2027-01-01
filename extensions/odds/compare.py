"""Compare early cases with explicit directed edges and unpacked powers."""

from hashlib import sha256
from pathlib import Path

from experiment import check


def direct(n, length):
    # Use the first site as the most significant bit. Build the ordinary
    # and marked multigraphs, reversing each directed edge separately.
    m = 2**n
    places = [2**j for j in reversed(range(n))] + [0, 0]
    unmarked = [[x] for x in range(m)]
    marked = [[] for _ in range(m)]
    for x in range(m):
        for i in range(n):
            a, b, c = places[i:i+3]
            z = x ^ b ^ c if x & a else x
            y = x ^ a ^ b if x & a else x
            unmarked[x].extend([z] * 4)
            marked[x].extend([y] * 2)
            marked[y].extend([x] * 2)

    def steps(starts):
        # Scatter forward from the specified starts. Columns are mark counts.
        v = [[int(x in starts)] for x in range(m)]
        for k in range(1, length+1):
            w = [[0]*(k+1) for x in range(m)]
            for x, row in enumerate(v):
                for i, entry in enumerate(row):
                    if entry:
                        for y in unmarked[x]:
                            w[y][i] += entry
                        for y in marked[x]:
                            w[y][i+1] += entry
            v = w
            yield list(map(sum, zip(*w)))

    digest = sha256()
    least = None
    total = 0
    for h, s in zip(steps({0}), steps(set(places[:n]))):
        digest.update((" ".join(map(str, h+s))+"\n").encode("ascii"))
        for i in range(1, len(h)-1):
            d = h[i]**2 - h[i-1]*h[i+1] + h[i]*s[i] - h[i+1]*s[i-1]
            if d <= 0:
                raise ArithmeticError((n, len(h)-1, i, d))
            total += 1
            least = d if least is None else min(least, d)
    return total, least, digest.hexdigest()


def main():
    log = Path(__file__).with_name("records") / "counts.log"
    rows = log.read_text().splitlines()[1:]
    for n in range(1, 11):
        bits, limit, total, least, digest = rows[n-1].split()
        if int(bits) != n:
            raise ValueError(bits)
        length = int(limit) if n <= 6 else 28
        actual = direct(n, length)
        if actual != check(n, length):
            raise ArithmeticError((n, length, "different implementations"))
        if length == int(limit) and actual != (int(total), int(least), digest):
            raise ArithmeticError((n, length, "different record"))
        print(n, length, *actual, flush=True)


if __name__ == "__main__":
    main()
