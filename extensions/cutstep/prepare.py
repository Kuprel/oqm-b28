"""Build fixed-interval inputs for the Lean block proof and check the integer inequalities."""

import argparse
import hashlib
from pathlib import Path
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cutdata"))
sys.path.insert(0, str(ROOT / "cutlocal"))
from verify import verify
from signs import signs

N = 23
P = 19953373174076499632263372645
H = 131072
M = 10**29


def encode(x):
    return x.to_bytes(16, "little", signed=True)


def prepare(dest):
    from direct import find
    from propose import initial, save
    centers = initial(ROOT / "localize" / "roots.log")
    save(dest, find(N, centers[N]))


def normalize(data):
    """Keep the proposed w and y. Rescale z for a common interval."""
    size = 16 << N
    if len(data) != 64 + 3 * size or data[:16] != encode(N):
        raise ValueError("unexpected input size or header")
    h = int.from_bytes(data[32:48], "little")
    factor = (H + h - 1) // h
    header = b"".join(map(encode, (N, P, H, M)))
    z = bytearray(size)
    base = 64 + 2 * size
    for i in range(0, size, 16):
        x = int.from_bytes(data[base + i:base + i + 16], "little", signed=True)
        z[i:i+16] = encode(x * factor)
    return header + data[64:base] + z


def build(work, proposal=None):
    work = Path(work)
    work.mkdir(parents=True, exist_ok=True)
    if proposal is None:
        with tempfile.TemporaryDirectory() as temp:
            proposal = Path(temp) / "raw.bin"
            prepare(proposal)
            data = normalize(proposal.read_bytes())
    else:
        data = normalize(Path(proposal).read_bytes())
    with tempfile.TemporaryDirectory() as temp:
        source = Path(temp) / f"cut{N}.bin"
        source.write_bytes(data)
        verify(source)
        signs(source, hashlib.sha256(data).hexdigest())
    size = 16 << N
    start = 0
    for i, key in enumerate("wyz", 1):
        stop = 64 + i * size
        (work / f"cut{N}-{key}.bin").write_bytes(data[start:stop])
        start = stop


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--proposal", type=Path)
    args = parser.parse_args()
    build(args.directory, args.proposal)
