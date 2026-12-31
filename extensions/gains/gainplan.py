"""Generate the exact inputs, split the checks and audit every theorem."""
from pathlib import Path
import re
import expand,coordinates,batches
from expand import PARTS,TAGS,SCOPE
BASE="""
Core Lanes Matrix Step Real Bounds Forms Energy Maps Short Pair Coordinates
Aligned Round Layout Entries MatchLeft MatchRight Cost Dynamics Trees Charts
Joint Lift Reduction Remaining
""".split()
SOURCE=BASE+['Controls','Point','Implications','Complete']
SCRIPTS=['gainplan','expand','coordinates','batches','check']

def layout(src,out,emit=True):
    (out/'values').mkdir(exist_ok=True)
    def at(name):
        return src/f'InsetGain{name}.lean'
    def gen(key):
        return expand.inputs(src/'data',out,key,emit)
    groups=[[at(n)] for n in BASE]
    groups.append([coordinates.small(src/'data',out,i) for i in [0,1]])
    groups.append([at('Controls')])
    groups.extend([[gen(k)] for k in TAGS+PARTS])
    groups.append([expand.bind(out,key) for key in PARTS])
    groups.append([coordinates.params(out,key) for key in PARTS])
    groups.extend([[at('Point')],[at('Implications')]])
    for fn in (coordinates.chunks,batches.generate):
        for k in PARTS:
            *files,last=fn(out,k)
            groups.extend([files,[last]])
    return groups+[[at('Complete')]]

def statements(files):
    names=[]
    for path in files:
        scope=[]
        for line in path.read_text().splitlines():
            if m:=re.match(r'^namespace (\S+)',line):
                scope.append(m[1])
            if m:=re.match(r'^end (\S+)',line):
                if m[1]!=scope.pop():raise ValueError((path,line))
            if m:=re.match(r'^(?:@\[simp\] )?theorem (\S+)',line):
                names.append('.'.join(scope+[m[1]]))
        if scope:raise ValueError(path)
    if len(names)!=len(set(names)):raise ValueError('Duplicate theorem name')
    return names

def audit(names):
    return 'import InsetGainComplete\n\n'+''.join('#print axioms '+n+'\n' for n in names)
