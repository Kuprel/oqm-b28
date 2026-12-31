"""Convert a trial Gram factor and a starting series into rows of exact integers."""
import hashlib
from pathlib import Path
import sys
import time
import struct
import zlib
import zipfile

BITS = 280
BIAS = 1 << 132
SCALE = 1 << 20


def shifted(items):
    return int.from_bytes(b"".join(
        (a + BIAS).to_bytes(BITS//8, "little") for a in items), "little")


def write_data(folder, source, factor, n, digest, ext):
    sys.path.insert(0,str(ext))
    import dyadic
    if hashlib.sha256(source.read_bytes()).hexdigest() != digest:
        raise ValueError("Unexpected input series")
    with zipfile.ZipFile(source) as f:
        A = dyadic.coefficients(f, "A", (2,n,n))
        signs = dyadic.coefficients(f, "s", (n,))
    if any(s not in (-1, 1) for s in signs):
        raise ValueError("Invalid sign")
    # In each column just one of the two original matrices can contribute.
    # The other entries are checked when constructing the starting series.
    A = [x+y for x,y in zip(A[:n*n],A[n*n:],strict=True)]
    raw = zlib.decompress(factor.read_bytes())
    L = struct.unpack("<"+str(n*n)+"i",raw)
    base = shifted([0]*n)
    print("Packing",n,"rows",flush=True)
    for order in ("Forward","Reverse"):
        t=time.monotonic()
        outL=folder/("Factor"+order+".bin")
        outD=folder/("Product"+order+".bin")
        stride=1 if order=="Forward" else -1
        size=n*(BITS//8)
        rows=[]
        with outL.open("wb") as f:
            for i in range(n):
                xs=L[i*n:(i+1)*n]
                if any(abs(x) > (1<<25) or (signs[i]!=signs[j] and x != 0)
                       for j,x in enumerate(xs)):
                    raise ValueError("Invalid proposed factor")
                v=shifted(xs[::stride])
                f.write(v.to_bytes(size,"little"))
                rows.append(v-base)
        with outD.open("wb") as f:
            for i in range(n):
                v=sum(x*y for x,y in zip(A[i*n:(i+1)*n],rows,strict=True))
                f.write((base+v).to_bytes(size,"little"))
        print(order,round(time.monotonic()-t,2),"s",flush=True)
