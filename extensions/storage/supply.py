"""Construct candidate integers for the five-block residual at 0.12943.

No Python computation is assumed correct in the Lean proof. In particular
Lean checks every entry of the supplied columns and all row inequalities.
"""
from pathlib import Path
import hashlib
import zipfile
import zlib
import sys

N=1115
D=4*N+2
BITS=544
LENGTHS=(N,N,N,2,N)
SCOPE="Theory.KitaevCut.Inset.Machine.Storage"
OPTIONS="""set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024
"""

def unpack(path,size,expected):
    src=zlib.decompress(path.read_bytes())
    if len(src)!=size*expected:
        raise ValueError(path)
    return [int.from_bytes(src[i:i+size],"little",signed=True) for i in range(0,len(src),size)]

def pack(seq,bias=167,width=BITS):
    return b''.join((x+(1<<bias)).to_bytes(width//8,'little') for x in seq)

def signrow(seq):
    return b''.join(int(x).to_bytes(BITS//8,'little') for x in seq)

def write_inputs(seed,series,zero,folder):
    sys.path.insert(0,str(seed))
    import dyadic
    if hashlib.sha256(series.read_bytes()).hexdigest()!=dyadic.FILES[1][-1]:
        raise ValueError("Changed starting series")
    with zipfile.ZipFile(series) as f:
        U,V=(dyadic.coefficients(f,k,(N,)) for k in ['a','b'])
        A=dyadic.coefficients(f,'A',(2,N,N))
        neg=[x<0 for x in dyadic.coefficients(f,'s',(N,))]
    mass=sum(x*y for x,y in zip(U,V))
    a=[(x*12943<<316)//(200000*mass) for x in U]
    b=[x<<148 for x in V]
    p,q=(unpack(zero/(key+'0.z'),31,N) for key in ['row','col'])
    u,v,w=([0]*N for _ in range(3))
    for i in range(N):
        for j in range(N):
            z=A[N*N+N*i+j]<<148
            if z:
                u[i]+=z*b[j]
                v[i]+=z*q[j]
                w[j]+=z*p[i]
    for key,seq in zip('uvw',(u,v,w)):
        (folder/(key+'.bin')).write_bytes(pack(seq,495,496))
    f=[0]*(2*N)+[(200000*x+12943*y)//(100000<<304) for x,y in zip(u,v)]+[0,-2<<160]+[x>>72 for x in b]
    g=[x>>72 for x in a]+[(x*212943)//(100000<<72) for x in a]+[x>>72 for x in a]+[(12943<<160)//200000,0]+[(-12943*x)//(100000<<304) for x in w]
    sy=neg*3+[False,True]+[not x for x in neg]
    if len(f)!=D or len(g)!=D or any((not j and x) for x,j in zip(f,sy)) or max(map(abs,f+g))>=1<<167:
        raise ValueError("Invalid front or last vector")
    (folder/'last.bin').write_bytes(pack(f))
    (folder/'even.bin').write_bytes(signrow(not x for x in sy))
    (folder/'odd.bin').write_bytes(signrow(sy))
    (folder/'cy.bin').write_bytes(pack((x*81)//(80<<304) for x in u))
    (folder/'cx.bin').write_bytes(pack((x*81)//(80<<72) for x in b))
    print("Vectors ready", flush=True)
    from contextlib import ExitStack
    with ExitStack() as s:
        handles=[s.enter_context((folder/(key+'.bin')).open('wb')) for key in 'LKRH']
        for j in range(N):
            L,K,R,H=[],[],[],[]
            for i in range(N):
                diff=neg[i]!=neg[j]
                t=A[int(diff)*N*N+i*N+j]<<148
                L.append(((-81 if diff else 81)*t)//(80<<72))
                K.append(((-212943 if diff else 12943)*81*t)//(8000000<<72))
                R.append(81*t//(80<<72))
                H.append((81*12943*(b[i]*p[j]-q[i]*a[j]))//(8000000<<304))
            for handle,col in zip(handles,(L,K,R,H)):
                if max(map(abs,col))>=1<<167:
                    raise ValueError("Oversize transition")
                handle.write(pack(col))
    print("Columns ready",flush=True)

def write_rows(proposals,folder,indices=range(5)):
    for i in indices:
        h=LENGTHS[i]
        blocks=[]
        for j,w in enumerate(LENGTHS):
            path=proposals/f'{min(i,j)}{max(i,j)}.z'
            data=unpack(path,22,h*w)
            blocks.append([data[k*w:(k+1)*w] if i<=j else data[k::h] for k in range(h)])
        with (folder/f'X{i}.bin').open('wb') as handle:
            for k in range(h):
                row=sum([x[k] for x in blocks],[])
                if len(row)!=D or max(map(abs,row))>=1<<173:
                    raise ValueError("Oversize matrix entry")
                handle.write(pack(row,173))
        print("Block row",i,"ready",flush=True)
