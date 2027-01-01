"""Certify local signs on all suffixes using the integer enclosure of the kernel vector."""

import argparse
import sys
from pathlib import Path

CODES = Path(__file__).resolve().parent.parent / "cutdata"
sys.path.insert(0, str(CODES))
from verify import read, require

PRECISION = 10**9


def signs(path, expected):
    n, _, _, _, w, y, z, digest = read(path)
    del y
    require(digest == expected, "unexpected certificate hash")
    parity = [1 - 2 * (x.bit_count() % 2) for x in range(len(w))]
    min_flips = min_mass = PRECISION
    rows = 0
    for j in range(n):
        step = 1 << j
        double = 2 * step
        last = j == n - 1
        for start in range(0, len(w), 4 * step):
            score = total = error = 0
            mass = absolute = lost = 0
            for off in range(step):
                x = start + off
                sign = parity[off]
                r = x + step
                s = r if last else r + double
                a = w[x] - w[s]
                ra = z[x] + z[s]
                if last:
                    b, rb = a, ra
                else:
                    b = w[x + double] - w[r]
                    rb = z[x + double] + z[r]
                weight = a * b
                score += sign * weight
                total += abs(weight)
                error += abs(a) * rb + abs(b) * ra + ra * rb
                prod = w[r] * w[s]
                mass += sign * prod
                absolute += prod
                lost += w[r] * z[s] + w[s] * z[r] + z[r] * z[s]
            require(
                score > error,
                f"neighboring flips n={n} j={j} suffix={start // (4 * step)}",
            )
            require(mass > lost, f"occupied n={n} j={j} suffix={start // (4 * step)}")
            min_flips = min(min_flips, PRECISION * (score - error) // (total + error))
            min_mass = min(min_mass, PRECISION * (mass - lost) // (absolute + lost))
            rows += 1
    require(rows == 1 << (n - 1), "wrong number of suffixes")
    print(
        f"n={n} slices={rows} flips={min_flips} occupied={min_mass} sha256={digest} PASS",
        flush=True,
    )


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("directory", type=Path)
    args.add_argument("sizes", type=int, nargs="+")
    opts = args.parse_args()
    records = (CODES / "verification.log").read_text().splitlines()
    for n in opts.sizes:
        row = records[n - 2]
        require(row.startswith(f"n={n} ") and row.endswith(" PASS"), "unrecorded size")
        signs(opts.directory / f"cut{n}.bin", row.split("sha256=")[1].split()[0])


if __name__ == "__main__":
    main()
