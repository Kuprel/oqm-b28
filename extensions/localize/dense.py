"""Check small instances by independent dense integer arithmetic."""
from math import isqrt
import os
from pathlib import Path
import struct
import subprocess
import tempfile

from cross import read_rows

SOURCE = Path(__file__).resolve().parent
DEN = 10**16


def require(condition, message):
    if not condition:
        raise ValueError(message)


def charge(n, p, unit):
    """Return unit times the signed charge at p/unit. unit=0 gives p Γ."""
    if n == 0:
        return [[p-unit]]
    child = charge(n-1, p, unit)
    m = 1 << (n-1)
    d = [[0]*(2*m) for _ in range(2*m)]
    for i in range(m):
        for j in range(m):
            d[2*i][2*j] = child[i][j]
            d[2*i+1][2*j+1] = -child[i][j]
        d[2*i][2*i+1] = d[2*i+1][2*i] = p
        d[2*i+1][2*(i ^ (1 if m > 1 else 0))+1] -= 2*unit
    return d


def dot(row, v):
    return sum(a*b for a,b in zip(row, v))


def matvec(matrix, v):
    return [dot(row, v) for row in matrix]


def ceil_div(a, b):
    return -((-a)//b)


def reflection(m):
    # Pair each bit with every bit before its reflected boundary.
    table = []
    for x in range(m):
        row = []
        for y in range(m):
            e = sum(((y>>i)&1)*(x % (m>>i)).bit_count() for i in range(m.bit_length()-1))
            row.append(1-2*(e&1))
        table.append(row)
    return table


def validate(data, result):
    n, p = struct.unpack("=qq", data[:16])
    m = 1<<n
    w = struct.unpack(f"={m}q", data[16:])
    row = read_rows(result, first=n, last=n)[n]
    require(p == row["center"] and min(w)>0, "proposal normalization")
    d = charge(n,p,DEN)
    g = charge(n,1,0)
    f = reflection(m)
    # Verify reflection, charge, direction and all required tree edges.
    for i in range(m):
        for j in range(m):
            require(d[i][j]==d[j][i] and g[i][j]==g[j][i] and f[i][j]==f[j][i], "symmetry")
            require(dot(g[i],g[j]) == (n+1)*(i==j), "direction")
            require(dot(f[i],f[j]) == m*(i==j), "reflection")
            require(dot(f[i],d[j]) == dot(d[i],f[j]), "commutator")
            if i!=j:
                require(dot(d[i],d[j]) <= 0, "square signs")
    residual = matvec(d, w)
    err = [ceil_div(abs(t), DEN) for t in residual]
    square = matvec(d, residual)
    require(all(v*10**7 >= -DEN**2*u for u,v in zip(w,square)), "row error")
    slope = matvec(g,w)
    norm = dot(w,w)
    require(dot(slope,w) >= norm, "slope")
    # Follow every path separately. This does not use the fast mass update.
    mass = [0]*m
    def parent(x):
        low = x&-x
        return x^((3*low)%m)
    for i in range(m):
        j = i
        for _ in range(n+1):
            mass[j] += w[i]**2
            if not j:
                break
            j = parent(j)
        else:
            raise ValueError("path too long")
    load = 0
    for i in range(1,m):
        j = parent(i)
        require(dot(d[i],d[j]) <= -2*p*DEN, "tree edge")
        load = max(load,ceil_div(mass[i],w[i]*w[j]))
    require(load == row["load"] and mass[0] == norm, "mass")
    # All small instances use the initial skew part directly.
    require(row["pass"]==0, "unexpected correction at small size")
    a = [sum(g[i][j]*w[j]*(1 if i>j else -1) for j in range(m) if j!=i)
         for i in range(m)]
    for i, b in enumerate(matvec(f,a)):
        # Exact ceil(b/sqrt(m)), computed without a rational approximation.
        lower = isqrt((b*b)//m)
        upper = -lower if b < 0 else lower+int(lower**2*m < b*b)
        z = 2*slope[i]+a[i]-upper
        require(z>0 and 2*abs(residual[i])<row["coarse"]*z, "pointwise error")
    require(row["radius"]==row["coarse"] or
            4*DEN**2*dot(err,err)<row["radius"]**2*norm, "refined bound")


def main():
    if hasattr(os,"nice"):
        os.nice(max(0,19-os.nice(0)))
    seeds = [0,0,.577,.502,.453,.417,.390,.369]
    with tempfile.TemporaryDirectory(prefix="b28-small-") as tmp:
        prop, verify = (str(Path(tmp)/k) for k in ("proposal","verify"))
        for out in [prop,verify]:
            subprocess.run([os.environ.get("CXX","g++"), "-std=c++17", "-O2",
                            "-fsanitize=undefined", "-fno-sanitize-recover=all",
                            str(SOURCE/(Path(out).name+".cpp")), "-o", out], check=True)
        for n in range(2,8):
            data = subprocess.run([prop,str(n),str(seeds[n])],capture_output=True,check=True).stdout
            raw = subprocess.run([verify],input=data,capture_output=True,check=True)
            validate(data,raw.stdout.decode())
        print("Dense integer checks passed for 2 through 7 free bits.")
        def edit(i,value):
            return data[:8*i]+struct.pack("=q",value)+data[8*i+8:]
        corrupt = [b"",data[:-1],data+b"0",edit(0,31),edit(1,DEN//6),edit(1,DEN),
                   edit(2,0),edit(2,1<<57),edit(2,1),edit(3,1<<55),edit(7,-1)]
        for case in corrupt:
            q = subprocess.run([verify],input=case,capture_output=True)
            require(q.returncode==1 and not q.stdout and q.stderr.startswith(b"rejected: "),
                    "corrupt input accepted or crashed")
        print(f"All {len(corrupt)} malformed or invalid inputs rejected.")


if __name__ == "__main__":
    main()
