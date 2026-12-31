"""Emit the two small dyadic models and the coefficient comparisons."""
from pathlib import Path
import zlib
from expand import SCOPE,OPTIONS,state,PARTS

def nums(src,key,width,n):
    x=zlib.decompress((src/(key+'.z')).read_bytes())
    if len(x)!=width*n:raise ValueError(key)
    return [int.from_bytes(x[i:i+width], 'little',signed=True) for i in range(0,len(x),width)]

def rows(xs,width):
    return b''.join((x+(1<<(8*width-1))).to_bytes(width,'little') for x in xs)

def small(src,out,i):
    n=83
    q=str(i)
    lines=['import InsetGainMaps','import InsetGuardJoin','import InsetGuardTests','import InsetStoreVectors','',OPTIONS,'namespace '+SCOPE,'']
    folder=out/'values'
    folder.mkdir(exist_ok=True)
    def digits(prefix,x,width,m):
        name=prefix+q
        (folder/(name+'.bin')).write_bytes(x)
        body=f'guardRows% "values/{name}.bin" size {width} count {m}'
        if m==1: body=f'({body}) 0'
        return body
    S=nums(src,'Sign'+q,1,n)
    if set(S)!={0,1}:raise ValueError('Invalid parity code')
    neg=sum(x<<j for j,x in enumerate(S))
    a=nums(src,'In'+q,12,n)
    b=nums(src,'Out'+q,12,n)
    if any(S[i] and (a[i] or b[i]) for i in range(n)):raise ValueError('Input parity')
    T=nums(src,'T'+q,12,n*n)
    def pack(prefix,data,k,m=1):
        return digits(prefix,rows(data,k),n*k,m)
    lines+=[f'noncomputable def v{q} : Short :=',
            f'  ⟨⟨{neg}, {pack("In",a,12)},',
            f'    {pack("Out",b,12)},',
            f'    {pack("T",T,12,n)}⟩,',
            f'    ⟨{pack("P",nums(src,"P"+q,31,n),31)},',
            f'     {pack("Q",nums(src,"Q"+q,31,n),31)},',
            f'     {sum(x*y for x,y in zip(a,b,strict=True))}⟩⟩','',
            f'noncomputable def mix{q} : Joint := ⟨Storage.source,v{q},1115,83⟩','']
    L=nums(src,'Guard'+q,4,n*n)
    def shifted(xs):return sum((x+(1<<132))<<(280*j) for j,x in enumerate(xs))
    base=shifted([0]*n)
    names=[]
    for flag in range(2):
        xs=[shifted(L[j*n:(j+1)*n][::1-2*flag]) for j in range(n)]
        ys=[base+sum(T[j*n+k]*(xs[k]-base) for k in range(n)) for j in range(n)]
        for kind,items in zip(['Fac','Mul'],[xs,ys],strict=True):
            code=digits(kind+str(flag),b''.join(x.to_bytes(n*35,'little') for x in items),n*35,n)
            names.append(code)
    lines += [f'noncomputable def guard{q} : Guard.Proposal :=',
              '  ⟨'+',\n   '.join(names[j] for j in (0,2,1,3))+'⟩','',
              f'noncomputable def good{q} := Guard.rowTest v{q}.s 83 guard{q}','',
              f'theorem sound{q} : Guard.Accepted v{q}.s 83 guard{q} := by',
              '  refine ⟨by decide,by decide,?_⟩',
              f'  exact Guard.complete good{q} 83 (by decide +kernel)','',
              'end '+SCOPE,'']
    path=out/f'InsetGainMix{q}.lean'
    path.write_text('\n'.join(lines), encoding="utf-8", newline="\n")
    return path

def params(out,key):
    left,i,j=key
    n=state(key)
    a,b,limit=[(4047,4000,110),(81,80,164)][int(i)]
    limit+=6*int(left=='R')
    lines=[f'import InsetGainMix{i}',f'import InsetGain{key}Data','',OPTIONS,'namespace '+SCOPE,'',
           f'noncomputable def cfg{key} : Config :=',
           f'  ⟨mix{i},⟨{a},{b},{limit}⟩,{str(left=="L").lower()},{str(j=="1").lower()}⟩','',
           f'noncomputable def passMap{key} := cfg{key}.testMaps {key}','',
           f'theorem vectors{key} : cfg{key}.testVectors {key} = true := by decide +kernel','',
           'end '+SCOPE,'']
    path=out/f'InsetGainParams{key}.lean'
    path.write_text('\n'.join(lines), encoding="utf-8", newline="\n")
    return path

if __name__=='__main__':
    for i in [0,1]:print(small(Path('data'),Path('.'),i))
    for key in PARTS:print(params(Path('.'),key))

def chunks(out,key):
    import sys
    import runs
    before=runs.SCOPE
    runs.SCOPE=SCOPE
    try:
        files,last=runs.batches(out,'Map'+key,'Params'+key,state(key),2,64)
    finally:runs.SCOPE=before
    result=[]
    for k in files+[last]:
        new=out/k.name.replace('InsetStore','InsetGain')
        new.write_text(k.read_text(encoding="utf-8").replace('InsetStore','InsetGain'), encoding="utf-8", newline="\n")
        k.unlink()
        result.append(new)
    return result
if __name__=='__main__':
    for key in PARTS:
        f=chunks(Path('.'),key)
        Path('Map'+key+'.list').write_text(''.join(j.stem+'\n' for j in f[:-1]), encoding="utf-8", newline="\n")
