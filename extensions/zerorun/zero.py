"""Expand two trial vectors and emit the exact integer obligations for Lean."""
from pathlib import Path
import zlib

MASS=24212756085726550854476880686689770595971170742496
N=1115
HERE=Path(__file__).resolve().parent
SCOPE="Theory.KitaevCut.Inset.Machine.ZeroRun"
OPTIONS="""set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512
"""

def integer(path):
    raw=zlib.decompress(path.read_bytes())
    if len(raw)!=N*31:
        raise ValueError(path)
    return "(nat_lit 0x"+bytes(x if i%31!=30 else x^128 for i,x in enumerate(raw))[::-1].hex()+")"

def write(out):
    data = out/'InsetZeroData.lean'
    data.write_text(f"""import InsetZeroCoeffs
import InsetSeedWindowData
import InsetGuardJoin

{OPTIONS}
namespace {SCOPE}
open Guard
def proposed : Trial where
  row := {integer(HERE/'row0.z')}
  col := {integer(HERE/'col0.z')}
  mass := {MASS}

noncomputable def pass := check Dyadic.windowData {N} proposed

theorem exact_mass : Dyadic.windowData.tally {N} = proposed.mass := Dyadic.windowData_tally

theorem large : 2^164 < proposed.mass := by decide +kernel

end {SCOPE}
""", encoding="utf-8", newline="\n")
    indices = []
    tests=[]
    for a in range(0,N,128):
        name=out/f'InsetZeroBatch{a:04d}.lean'
        lines=['import InsetZeroData','',OPTIONS,'namespace '+SCOPE,'']
        for i in range(a,min(N,a+128),8):
            m=min(8,N-i)
            lines+= [f'theorem group{i} : KitaevCheck.every (fun j => pass (j+{i})) {m} = true := by',
                     '  decide +kernel','']
            indices.append((i,m))
        lines+=['end '+SCOPE,'']
        name.write_text('\n'.join(lines), encoding="utf-8", newline="\n")
        tests.append(name)
    allfile=out/'InsetZeroAll.lean'
    lines = ['import '+p.stem for p in tests]+['',OPTIONS,'namespace '+SCOPE,'open Guard','']
    def tree(g):
        if len(g)==1:
            a,b=g[0];return f'group{a}',a,b
        k=len(g)//2
        l,a,b=tree(g[:k]);r,d,c=tree(g[k:])
        if a+b!=d:
            raise ValueError('Nonconsecutive rows')
        return f'(Guard.join pass {a} {b} {c}\n    {l}\n    {r})',a,b+c
    proof,a,b=tree(indices)
    if a or b!=N:raise ValueError('Missing rows')
    lines+= [f'theorem full : ∀ i < {N}, pass i = true :=',f'  complete pass {N} {proof}','',
             f'theorem checked : Checked Dyadic.windowData {N} proposed :=',
             '  ⟨exact_mass,large,full⟩','','end '+SCOPE,'']
    allfile.write_text('\n'.join(lines), encoding="utf-8", newline="\n")
    return [data,*tests,allfile]

if __name__=="__main__":write(HERE)
