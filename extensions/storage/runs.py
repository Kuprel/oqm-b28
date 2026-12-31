from pathlib import Path
from supply import SCOPE,OPTIONS,N,D

def batches(out,key,module,count,size,step):
    files=[]
    groups=[]
    test="pass"+key
    for start in range(0,count,step):
        target=out/f'InsetStore{key}{start:04d}.lean'
        lines=[f'import InsetStore{module}', '', OPTIONS, 'namespace '+SCOPE, '']
        for i in range(start,min(start+step,count),size):
            length=min(size,count-i)
            name=f'group{key}{i}'
            lines += [f'theorem {name} : KitaevCheck.every (fun j => {test} (j+{i})) {length} = true := by',
                      '  decide +kernel','']
            groups.append((i,length,name))
        lines+=['end '+SCOPE,'']
        target.write_text('\n'.join(lines), encoding="utf-8", newline="\n")
        files.append(target)
    def tree(items):
        if len(items)==1:return items[0]
        mid=len(items)//2
        i,m,f=tree(items[:mid])
        j,n,g=tree(items[mid:])
        if i+m!=j:raise ValueError("Missing entries")
        return i,m+n,f'(Guard.join {test} {i} {m} {n}\n   {f}\n   {g})'
    i,n,proof=tree(groups)
    if i!=0 or n!=count:raise ValueError("Unexpected length")
    lines=['import '+f.stem for f in files]+['',OPTIONS,'namespace '+SCOPE,'',
        f'theorem all{key} : ∀ i < {count}, {test} i = true :=',
        f'  Guard.complete {test} {count} {proof}','','end '+SCOPE,'']
    last=out/f'InsetStoreAll{key}.lean'
    last.write_text('\n'.join(lines), encoding="utf-8", newline="\n")
    return files,last

def aux(out):return batches(out,'Aux','Vectors',N,8,128)
def col(out):return batches(out,'Col','Table',N,4,64)
def row(out):return batches(out,'Row','Point',D,1,32)
if __name__=='__main__':
    for f in (aux,col,row):
        files,last=f(Path('.'))
        Path(f.__name__+'.list').write_text(''.join(x.stem+'\n' for x in files), encoding="utf-8", newline="\n")

def rows(out):
    modules=[]
    for i,count in enumerate([N,N,N,2,N]):
        module=out/f'InsetStoreX{i}.lean'
        module.write_text(f"""import InsetGuardReader

{OPTIONS}
namespace {SCOPE}

noncomputable def X{i} : Nat → Nat := guardRows% "values/X{i}.bin" size {D*68} count {count}

end {SCOPE}
""", encoding="utf-8", newline="\n")
        modules.append(module)
    return modules
