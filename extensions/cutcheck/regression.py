"""Compare the native checks with the Python reference on small test cases."""

import contextlib
import hashlib
import io
from pathlib import Path
import random
import sys
import tempfile

from quick import checked, compile_exact

BASE = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(BASE / "cutdata"))
sys.path.insert(0, str(BASE / "cutlocal"))
from verify import verify
from signs import signs

# The n=2 certificate identified by the hash in cutdata/verification.log.
SAMPLE = [
    2, 45742400955009932534161870629, 2, 2409753358320702745761505133785455,
    5192296858534827628530496329220096, 1391271750107062441384495597717320,
    2409753358320702745761505133785456, 1391271750107062441384495597717320,
    0, 0, 0, 0, 0, 36756720, 37385633, 27997096,
]


def encode(words):
    return b"".join(x.to_bytes(16, "little", signed=True) for x in words)


def native(lib, data):
    with contextlib.redirect_stdout(io.StringIO()) as out:
        try:
            checked(lib, data)
        except ValueError:
            return None
        return out.getvalue()


def reference(path, data):
    path.write_bytes(data)
    with contextlib.redirect_stdout(io.StringIO()) as out:
        try:
            verify(path)
            signs(path, hashlib.sha256(data).hexdigest())
        except ValueError:
            return None
        return out.getvalue()


def main():
    lib = compile_exact(trap=True)
    raw = encode(SAMPLE)
    digest = hashlib.sha256(raw).hexdigest()
    if digest != "88d22406cf01cb5a239b910054f7ad31364687bcec9a170029d1e746d3c0876c":
        raise ValueError("bad fixture")
    rng = random.Random(260127)
    tests = [raw, raw[:-1], raw[:48], raw + bytes(16)]
    for i in range(1, len(SAMPLE)):
        for v in [0, -1, 2**127-1, -2**127] + [SAMPLE[i] + a for a in (-1, 1)]:
            tests.append(encode(SAMPLE[:i] + [v] + SAMPLE[i+1:]))
    for _ in range(2000):
        a = SAMPLE.copy()
        i = rng.randrange(1, len(a))
        a[i] += rng.choice([-1, 1]) << rng.randrange(126)
        tests.append(encode(a))

    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / "test.bin"
        count = 0
        for k, data in enumerate(tests):
            expected = reference(path, data)
            actual = native(lib, data)
            if actual != expected or (k == 0 and actual is None):
                raise ValueError(f"disagreement at index {k}")
            count += actual is not None
    print(f"Matched {len(tests)} reference results. Accepted {count} and rejected {len(tests)-count}.")


if __name__ == "__main__":
    main()
