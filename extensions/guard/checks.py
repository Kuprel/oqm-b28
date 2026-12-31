"""Compile exact integer tests for all rows of the Lyapunov factor."""
from pathlib import Path

N = 1115
GROUP = 4
STEP = 32
SCOPE = 'Theory.KitaevCut.Inset.Machine.Guard'
OPTIONS = """set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
"""

def write(out):
    groups = []
    blocks = []
    for start in range(0,N,STEP):
        lines = ["import InsetGuardValues", "", OPTIONS, "namespace "+SCOPE,""]
        for i in range(start,min(start+STEP,N),GROUP):
            size = min(GROUP,N-i)
            groups.append((i,size))
            lines += [f'theorem group{i} : KitaevCheck.every (fun j => validRow (j+{i})) {size} = true := by',
                      '  decide +kernel','']
        lines += ['end '+SCOPE, '']
        target = out / f"InsetGuardBatch{start:04d}.lean"
        target.write_text('\n'.join(lines), encoding="utf-8", newline="\n")
        blocks.append(target)
    return blocks,groups

if __name__ == "__main__":
    write(Path.cwd())


def collect(out,blocks,groups):
    lines = ["import InsetGuardJoin", "import InsetGuardTests"]
    lines.extend("import "+p.stem for p in blocks)
    lines += ["", OPTIONS, "namespace "+SCOPE, ""]
    def combine(part,level):
        if len(part) == 1:
            i,k=part[0]
            return (i,k,'group'+str(i))
        mid=len(part)//2
        a,b,L=combine(part[:mid],level+1)
        next_start,c,R=combine(part[mid:],level+1)
        if next_start != a+b:
            raise RuntimeError('Nonconsecutive rows')
        return a,b+c,('join validRow %d %d %d\n' % (a,b,c)
              + '  '*(level+2) + '(' + L + ')\n' + '  '*(level+2) + '(' + R + ')')
    x,m,pf=combine(groups,0)
    if x!=0 or m!=N:
        raise ValueError('Missing rows')
    lines += [f'theorem allRows : ∀ i < {N}, validRow i = true :=',
              f'  complete validRow {N} ({pf})','',
              f'theorem accepted : Accepted Dyadic.windowData {N} proposal :=',
              '  ⟨by decide,by decide,allRows⟩','',
              'end '+SCOPE, '']
    target = out / 'InsetGuardAll.lean'
    target.write_text('\n'.join(lines), encoding="utf-8", newline="\n")
    return target
