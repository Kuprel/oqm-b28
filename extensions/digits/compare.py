"""Check that the decoded Lean tables reproduce the public six-site JSON file."""

import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
SIX = HERE.parent / "six"
M = 793


def require(condition, message):
    if not condition:
        raise ValueError(message)


def table(name, start, end):
    source = (HERE / name).read_text(encoding="utf-8")
    require(source.count(start) == source.count(end) == 1, "table boundaries")
    return source.split(start)[1].split(end)[0]


def columns():
    body = table("DigitData.lean", "def columns5", "def gram5")
    data = [int(t, 16) for t in re.findall(r"fun _ => (0x[0-9a-f]+)", body)]
    require(len(data) == 32, "dimension")
    require(max(data) < 1 << (128*M), "extra digits")
    rows = []
    for i in range(M):
        rows.append([((x >> (128*i)) & ((1 << 128)-1)) - (1 << 50) for x in data])
    return rows


def record(q, count, data):
    x, count = int(data, 16), int(count)
    terms = []
    for _ in range(count):
        field = x & ((1 << 352)-1)
        terms.append([field >> 10, (field & 1023) % M])
        x >>= 352
    require(x == 0, "extra terms")
    # The Lean list is constructed in reverse order. Addition is commutative.
    return [int(q, 16), terms]


def weights():
    pattern = r"\((0x[0-9a-f]+), readTerms ([0-9]+) (0x[0-9a-f]+)\)"
    left, right = [], []
    for start in range(0, M, 100):
        body = table(f"DigitPart{start:03d}.lean", f"def rows{start}", f"theorem checked{start}")
        rows = [record(*entry) for entry in re.findall(pattern, body)]
        require(len(rows) == 2*min(100, M-start), "batch size")
        left.extend(rows[0::2])
        right.extend(rows[1::2])
    return left, right


if __name__ == "__main__":
    data = json.loads((SIX / "six.json").read_bytes())
    require([columns(), *weights()] == data, "data mismatch")
    print("Matched all 793 vectors and 1586 representations.")
