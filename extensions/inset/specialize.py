"""Build a separate namespace for the annulus [1.01175, 1.0125]."""
from pathlib import Path
import re
import sys

def source(root, part, short):
    return (root/part/f"Renewal{short}.lean").read_text(encoding="utf-8")


def part(text, start, stop):
    a = text.index(start)
    return text[a:text.index(stop,a)].rstrip()


def trunc(text, cut):
    return text[:text.index(cut)].rstrip() + "\n\nend\n" + text[text.rindex("end Theory."):]


def variants(ext):
    parts = ["algebra","newton","products","galerkin","residual","transfer",
             "strong","tree","moving","segments","adaptive","secant","chain","seam"]
    paths = {f.stem[7:]: f for p in parts for f in (ext/p).glob("Renewal*.lean")}
    sources = {}

    def add(name):
        if name in sources:
            return
        text = paths[name].read_text(encoding="utf-8")
        if name == "Thirds":
            text = text.replace("import RenewalFitted","import RenewalTreePoint")
        if name == "TreePoint":
            text = text.replace("import RenewalStrong","import RenewalHalf")
            text = trunc(text,"def Center")
        if name in ("FormData","ResidualData","TransferData"):
            text = trunc(text,"def Point")
        if name == "Criteria":
            # Only the general witness and two list identities are used.
            text = trunc(text,"theorem estimates")
            text = text.replace("import RenewalRunNorm","import RenewalProducts")
            text = text.replace("open Set Newton KitaevLimit","open Set Newton KitaevLimit Finset Lengths")
            summary = part(source(ext,'products','Telescope'),"theorem sum_level","theorem sum_next")
            reversal = part(source(ext,'products','RunAction'),"theorem reflected_run","theorem back_action")
            text = text.replace('noncomputable section\n','noncomputable section\n\n'+summary+'\n\n'+reversal+'\n')
            text = text[:text.index('/-!')] + text[text.index('set_option autoImplicit'):]
        for dep in re.findall(r'^import Renewal(\w+)',text,re.M):
            add(dep)
        text = text.replace("Renewal","Inset")
        text = text.replace("1.0125","1.01175").replace("1.01325","1.0125")
        sources[name] = text
    add("ThirdsForms")
    return {"Inset"+k:v for k,v in sources.items()}


def write(ext, dest):
    out=variants(ext)
    dest.mkdir(parents=True,exist_ok=True)
    for name,text in out.items():
        (dest/(name+".lean")).write_text(text, encoding="utf-8", newline="\n")
    return list(out)

if __name__=="__main__":
    for name in write(Path(sys.argv[1]),Path(sys.argv[2])):
        print(name)
