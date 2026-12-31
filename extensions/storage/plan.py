"""Module order, files and audits for the full displacement proof."""
from pathlib import Path
import re
import runs
from supply import SCOPE

THEORY = """
Coeffs Packing Evaluate Lanes Masks Columns Index Sums Both First Delta
Rescale Split Error Accurate Axes Model Round Auxiliary Support Floors
Perturb Coordinate Compare
""".split()
SOURCE = THEORY+["Vectors","Literals","Table","Transport","Point","Complete"]
DATA = [f"{i}{j}.z" for i in range(5) for j in range(i,5)]


def layout(src, work):
    def std(key):
        return [src/f"InsetStore{key}.lean"]
    groups=[std(key) for key in THEORY]
    aux,all_aux=runs.aux(work)
    col,all_col=runs.col(work)
    row,all_row=runs.row(work)
    groups.extend([std("Vectors"), aux, [all_aux], std("Transport"),
                   std("Literals"), std("Table"), col, [all_col],
                   runs.rows(work), std("Point"), row, [all_row], std("Complete")])
    return groups


def statements(files):
    names=[]
    for p in files:
        for m in re.findall(r'^(?:@\[simp\] )?theorem (\S+)',p.read_text(),re.M):
            names.append(SCOPE+"."+m)
    if len(set(names))!=len(names):
        raise ValueError("Duplicate theorem names")
    return names


def audit(names):
    return 'import InsetStoreComplete\n\n'+''.join('#print axioms '+s+'\n' for s in names)


if __name__ == "__main__":
    src=Path('.')
    groups=layout(src,src)
    files=sum(groups,[])
    names=statements(files)
    print(len(files),len(names),len(SOURCE),len(DATA))
    (src/'InsetStoreAudit.lean').write_text(audit(names))
    (src/'modules').write_text(''.join(p.stem+'\n' for p in files))
    (src/'sources').write_text(''.join('InsetStore'+key+'.lean\n' for key in SOURCE))
