"""Write untrusted candidate vectors for the local Lean tests."""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "siteproof"))
from confirm import SCALE, read, require, propose


def data(n):
    if n <= 16:
        return ROOT / "cutseq" / f"cut{n}.bin"
    return ROOT / "cutfast" / f"cut{n}.bin"


def generate(path, n):
    m, p, _, _, w, *_ = read(data(n))
    require(m == n, "size mismatch")
    with path.open("wb") as out:
        for i in range(1, n):
            a = propose(n, i, p/SCALE, w)
            out.write(b"".join(v.to_bytes(16, "little", signed=True) for v in a))


if __name__ == "__main__":
    for value in sys.argv[2:]:
        n = int(value)
        generate(Path(sys.argv[1]) / f"site{n}.bin", n)
        print("Generated", n, flush=True)
