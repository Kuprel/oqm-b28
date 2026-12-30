"""Write the exact seed series as integer constants for the Lean kernel.

The only floating-point operation is decoding a binary64 bit pattern.
The subsequent conversion and the checks use integer arithmetic.
"""
import ast
import hashlib
from math import prod
from pathlib import Path
import struct
import zipfile


FILES = (
    ("inset", "Earlier", 962, "f5742288ab5847e86baf1b44d4058b1381ab861929c31c525db6c86fc0aa7acb"),
    ("window", "Window", 1115, "1e3b4c8b9d16711cb805e044a1004614a57d0e37ffe3fb39ff3a9118b13fafa1"),
)


def coefficients(f, key, shape):
    with f.open(key + ".npy") as src:
        if src.read(8) != b"\x93NUMPY\x01\x00":
            raise ValueError("Expected a NumPy 1.0 header")
        header = ast.literal_eval(src.read(int.from_bytes(src.read(2), "little")).decode("ascii"))
        kind = "|i1" if key == "s" else "<f8"
        if header != dict(descr=kind, fortran_order=False, shape=shape):
            raise ValueError(header)
        payload = src.read()
    if kind == "|i1":
        return struct.unpack("<" + str(prod(shape)) + "b", payload)
    if len(payload) != prod(shape)*8:
        raise ValueError(key)
    result = []
    for value, in struct.iter_unpack("<d", payload):
        a, b = value.as_integer_ratio()
        n, rem = divmod(a << 84, b)
        if rem or not -(1 << 95) <= n < (1 << 95):
            raise ValueError("The proposed exact dyadic encoding does not fit")
        result.append(n)
    return result


def literal(n):
    return "(nat_lit 0x" + format(n, "x") + ")"


def row(values):
    # Little-endian digits. Each signed entry is biased by 2^95.
    return literal(int.from_bytes(b"".join(
        (v + (1 << 95)).to_bytes(12, "little") for v in values), "little"))


def tree(rows, lo, hi):
    if hi-lo == 1:
        return rows[lo]
    split = (lo+hi)//2
    return (f"(cond (Nat.ble i {split-1})\n   " + tree(rows, lo, split)
            + "\n   " + tree(rows, split, hi) + ")")


def encode(root, out, directory, name, n, expected):
    src = root / directory / "series.npz"
    if hashlib.sha256(src.read_bytes()).hexdigest() != expected:
        raise ValueError(f"Changed seed data in {src}")
    with zipfile.ZipFile(src) as f:
        a = coefficients(f, "a", (n,))
        b = coefficients(f, "b", (n,))
        A = coefficients(f, "A", (2, n, n))
        signs = coefficients(f, "s", (n,))
    neg = 0
    rows = []
    for i, sign in enumerate(signs):
        if sign not in (-1, 1):
            raise ValueError("Invalid sign")
        if sign == -1:
            neg |= 1 << i
            if a[i] or b[i]:
                raise ValueError("A vector violates parity")
        merged = []
        for j, other in enumerate(signs):
            address = i*n+j
            bit = int(sign != other)
            if A[(1-bit)*n*n+address]:
                raise ValueError("A transition violates parity")
            merged.append(A[bit*n*n+address])
        rows.append(row(merged))
    total = sum(x*y for x,y in zip(a,b,strict=True))
    if total <= 0:
        raise ValueError("Nonpositive initial dot product")
    code = name.lower() + "Data"
    text = f"""import InsetSeedRows

/-! Exact dyadic data from extensions/{directory}/series.npz. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
namespace Theory.KitaevCut.Inset.Machine.Dyadic

noncomputable def {code} : Data where
  neg := {literal(neg)}
  initial := {row(a)}
  terminal := {row(b)}
  rows i := {tree(rows, 0, n)}

theorem {code}_tally : {code}.tally {n} = {total} := by
  decide +kernel

theorem {code}_positive : 0 < {code}.tally {n} := by
  rw [{code}_tally]
  norm_num

end Theory.KitaevCut.Inset.Machine.Dyadic
"""
    target = out / ("InsetSeed"+name+"Data.lean")
    target.write_text(text, encoding="utf-8", newline="\n")
    print(directory, n, "states,", n*n, "active entries, numerator", total, flush=True)
    return target


def write(root: Path, out: Path):
    return [encode(root, out, *fields) for fields in FILES]
