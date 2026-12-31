"""Evaluate the integer selection rule on a table from tally --counts."""

from math import comb
from pathlib import Path
import sys


def selected(n, counts):
    k = n**2
    d = 2*k
    scale = n**k
    if len(counts) != k+1 or counts[0] != 2**(n-1)*scale:
        raise ValueError((n, "coefficient table"))
    if counts[1] != d*counts[0]:
        raise ValueError((n, "first coefficient"))
    if min(counts) < 0:
        raise ValueError((n, "negative count"))
    strict = all((j+1)*counts[j+1] < (d-j)*counts[j] for j in range(1,k))
    cap = scale*d**d
    marked = [j for j,c in enumerate(counts)
              if 8**n*c*j**j*(d-j)**(d-j) >= cap]
    if marked[0] != 0:
        raise ValueError((n, "missing endpoint"))
    split = max(j for j,c in enumerate(counts) if 8**n*c > scale*comb(d,j))
    if not all(8**n*c >= scale*comb(d,j) for j,c in enumerate(counts[:split])):
        split = "none"
    gap = max((b-a for a,b in zip(marked, marked[1:])), default=0)
    return (f"N={n} length={k} strict={int(strict)} split={split} selected={len(marked)} "
            f"last={marked[-1]} max_gap={gap} last_mod_1000000007={counts[-1] % 1000000007}")


def main(path):
    previous = 0
    with Path(path).open() as f:
        for line in f:
            n, *counts = map(int, line.split())
            if n < 3 or n <= previous:
                raise ValueError((n, previous))
            print(selected(n, counts))
            previous = n
    if previous < 3:
        raise ValueError("supply a count table")


if __name__ == "__main__":
    main(sys.argv[1])
