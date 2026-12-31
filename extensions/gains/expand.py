"""Expand the integer proposals for the two change-of-model tests."""
from pathlib import Path
import zlib
import sys

D=1198
TAGS=['L0','R0','L1','R1']
PARTS=['L00','R00','R01','L10','R10','R11']
SCOPE='Theory.KitaevCut.Inset.Machine.Gain'
OPTIONS='''set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024
'''

def state(tag):
    return D+2+int(tag[0]=='L')

def defs(tag):
    n=state(tag)
    m=n+2
    if len(tag)==2:
        return [('U',1,m),('f',1,m),('A',n,m)]
    if tag in PARTS:
        return [('B',n,m),('S',n,n),('C',D,D),('G',m,m)]
    raise ValueError(tag)

def pack(src,dst,count,width):
    data=zlib.decompress(src.read_bytes())
    if len(data)!=15*count*width:
        raise ValueError((src,len(data),15*count*width))
    with dst.open('wb') as f:
        for i in range(count):
            line=data[15*width*i:15*width*(i+1)]
            packed=b''.join((int.from_bytes(line[k:k+15],'little',signed=True)+(1<<115))
                .to_bytes(68,'little') for k in range(0,len(line),15))
            f.write(packed)

def inputs(inbox,out,tag,emit=True):
    lines=['import InsetGuardReader','',OPTIONS,'namespace '+SCOPE,'']
    for label,count,width in defs(tag):
        key=tag+label
        read=f'guardRows% "values/{key}.bin" size {68*width} count {count}'
        if emit:
            pack(inbox/(key+'.z'),out/'values'/(key+'.bin'),count,width)
        if count==1:
            lines+=[f'noncomputable def {key} : Nat := ({read}) 0']
        else:
            lines+=[f'noncomputable def {key} : Nat → Nat := {read}']
    lines+=['','end '+SCOPE,'']
    target=out/f'InsetGain{tag}Raw.lean'
    target.write_text('\n'.join(lines), encoding="utf-8", newline="\n")
    return target

def bind(out,key):
    tag=key[:2];flags=[tag+'0']+([tag+'1'] if tag[0]=='R' else [])
    n=state(tag)
    lines=['import InsetGainCore','import InsetGuardJoin']+[f'import InsetGain{t}Raw' for t in [tag]+flags]
    lines+=['',OPTIONS,'namespace '+SCOPE,'',
        f'noncomputable def {key} : Data :=',
        f'  ⟨{tag}U,{tag}f,{tag}A,{key}B,{flags[0]}S,{flags[-1]}S,{key}S,{key}C,{key}G⟩','',
        f'noncomputable def verify{key} := test {D} {n} {key}','',
        f'theorem initial{key} : initial {n} {key} = true := by decide +kernel','',
        'end '+SCOPE,'']
    target=out/f'InsetGain{key}Data.lean'
    target.write_text('\n'.join(lines), encoding="utf-8", newline="\n")
    return target

if __name__=='__main__':
    (Path('.')/'values').mkdir(exist_ok=True)
    for tag in sys.argv[1:]:
        print(inputs(Path('data'),Path('.'),tag),flush=True)
        if len(tag)==3:print(bind(Path('.'),tag),flush=True)
