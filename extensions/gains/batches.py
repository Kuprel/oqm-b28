from pathlib import Path
from expand import SCOPE,OPTIONS,TAGS,PARTS,state
import sys
HERE=Path(__file__).resolve().parent
def generate(out,tag):
    import runs
    before=runs.SCOPE
    runs.SCOPE=SCOPE
    try:
        n=state(tag)+2
        files,last=runs.batches(out,tag,tag+'Data',n,1,48)
    finally:runs.SCOPE=before
    result=[]
    for k in files+[last]:
        new = out/k.name.replace("InsetStore","InsetGain")
        s=k.read_text(encoding="utf-8").replace('InsetStore','InsetGain').replace('pass'+tag,'verify'+tag)
        new.write_text(s, encoding="utf-8", newline="\n")
        k.unlink()
        result.append(new)
    return result
if __name__=='__main__':
    for key in PARTS:
        seq=generate(Path('.'),key)
        print(key,len(seq))
        Path(key+'.list').write_text(''.join(x.stem+'\n' for x in seq[:-1]), encoding="utf-8", newline="\n")
