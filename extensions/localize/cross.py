"""Compare with the exact determinant counts and audit the new intervals."""
import argparse
from pathlib import Path
import re

def read_rows(text, first=2, last=None):
    rows = {}
    keys = ["bits","load","pass","center","coarse","radius","lower","upper"]
    for line in text.splitlines():
        f = line.split()
        if f[::2] != keys or len(f) != 2*len(keys):
            raise ValueError("malformed record")
        row = dict(zip(keys, map(int, f[1::2])))
        n = row["bits"]
        if n != first+len(rows):
            raise ValueError("unexpected order")
        if not (1 <= row["load"] <= 128 and 0 <= row["pass"] < 12 and
                0 < row["radius"] <= row["coarse"] <= 10**11 and
                row["center"]-row["lower"] == row["upper"]-row["center"] == row["radius"] and
                10**16//5 <= row["center"] <= 10**16):
            raise ValueError("bad interval at " + str(n))
        if n != first and not (row["upper"] < rows[n-1]["lower"]):
            raise ValueError("overlap or wrong order at " + str(n))
        rows[n] = row
    if not rows or last is not None and max(rows) != last:
        raise ValueError("missing sizes")
    return rows

def cross(table, rows):
    exact = {}
    for n, l, u in re.findall(r'^\| (\d+) \| \d+ \| 0\.(\d{12}) \| 0\.(\d{12}) \|', table, re.M):
        exact[int(n)] = (int(l)*10000, int(u)*10000)
    if set(exact) != set(range(1,17)):
        raise ValueError("incomplete comparison table")
    for n in range(2,17):
        a,b = exact[n]
        if not a < rows[n]["lower"] < rows[n]["upper"] < b:
            raise ValueError("not strictly inside prior bounds at " + str(n))
    print("All 15 shared intervals lie strictly inside the determinant bounds.")
    print(f"Disjoint and strictly decreasing for {min(rows)} through {max(rows)} free bits.")

if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    src = Path(__file__).resolve().parent
    ap.add_argument("record", nargs="?", type=Path, default=src/"roots.log")
    ap.add_argument("table", nargs="?", type=Path, default=src.parent/"krylov"/"README.md")
    ap.add_argument("--last", type=int, default=29)
    args = ap.parse_args()
    cross(args.table.read_text(), read_rows(args.record.read_text(), last=args.last))
