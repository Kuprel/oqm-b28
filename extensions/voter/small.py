"""Replay small directed-step counts, without packing, symmetry reduction or reversal."""

import os
from pathlib import Path
import subprocess
import sys


def example(n, length):
    words = [x for x in range(1 << n) if x.bit_count() % 2]
    steps = {}
    for x in words:
        ordinary, marks, voter = [], [], []
        for i in range(n):
            a = 1 << i
            b = 1 << ((i+1) % n)
            c = 1 << ((i+2) % n)
            ordinary.append(x ^ b ^ c if x & a else x)
            marks.append(x ^ b ^ c)
            if not x & a:
                marks.extend([x, x])
            voter.append(x ^ a ^ b if x & a else x)
        steps[x] = ordinary, marks, voter

    def walk(pos):
        table = {x: [1] for x in words}
        width = 1
        for t in range(length):
            width += t != pos
            nxt = {x: [0]*width for x in words}
            for x, paths in table.items():
                ordinary, marks, voter = steps[x]
                for y in voter if t == pos else ordinary:
                    r = nxt[y]
                    for j, v in enumerate(paths):
                        r[j] += v
                if t != pos:
                    for y in marks:
                        r = nxt[y]
                        for j, v in enumerate(paths):
                            r[j+1] += v
            table = nxt
        return [sum(col) for col in zip(*table.values())]

    return [walk(pos) for pos in range(length)]


def compare(program, n, k):
    expected = example(n, k)
    proc = subprocess.run([program, '--show', str(n), str(k)], capture_output=True,
                          text=True, check=True)
    rows = [list(map(int, line.split())) for line in proc.stdout.splitlines()]
    if rows != [[n, k, i, j, expected[i][j]] for i in range(k) for j in range(k)]:
        raise ValueError((n, k))
    if (n, k) == (3, 3) and (expected[0][1], expected[1][1]) != (456, 468):
        raise ValueError('small counterexample')
    print(f"N={n} length={k} matched={len(rows)}")


if __name__ == '__main__':
    exe = os.fspath(Path(sys.argv[1]).resolve())
    for size, length in [(3, 3), (3, 9), (4, 16), (5, 25), (6, 36),
                         (7, 13), (8, 14), (9, 15), (10, 16)]:
        compare(exe, size, length)
