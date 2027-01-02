"""Specialize the proved spatial estimates to 400 cells for the packed checks."""
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[2]


def fine(s):
    # N cells, 2N for the center, 4N for the displacement and taper.
    return re.sub(r"\b(?:200|400|800)\b",lambda m: str(2*int(m[0])),s)
def between(s,a,b):return s[s.index(a):s.index(b,s.index(a)+len(a))].rstrip()+'\n'
def cut(s):return (ROOT/'Kitaev/Cut'/(s+'.lean')).read_text()
def zone(s):return (ROOT/'extensions/localized'/('Zone'+s+'.lean')).read_text()
def generate():
    l=cut('Level')
    p="""import ZoneGrid

/-! Displacement scale and packed comparison at resolution 400. -/
set_option autoImplicit false
namespace Theory.KitaevCut.Zone.Fine
open Pack

"""+fine(between(l,'theorem top_clip','theorem trunc')+between(l,'theorem max4','theorem sq_L')+between(cut('Pack'),'def both','/-- Right decision')+between(l,'theorem pair_sound','theorem cost_ge')+between(zone('Grid'),'variable {T S W4','end Theory.KitaevCut.Zone'))+'\nend Theory.KitaevCut.Zone.Fine\n'
    yield 'FineGrid',p.replace('cond_true','Bool.cond_true').replace('cond_false','Bool.cond_false')
    for mod in ['Cost','Charge','Gate','Level']:
        s=fine(zone(mod)).replace('Theory.KitaevCut.Zone','Theory.KitaevCut.Zone.Fine')
        for imp in ['Cost','Charge','Grid','Gate']:
            s=s.replace('import Zone'+imp,'import Fine'+imp)
        if mod=='Cost':
            # More precision keeps the integer bills tight after doubling the resolution.
            exact=between(cut('Pack'),'def cost','def both')+between(l,'theorem cost_ge','theorem cost_lt')
            exact=exact.replace('20','43').replace('2^37','2^60')
            s=s.replace('def tax',exact+'\ndef tax').replace('Pack.cost','cost').replace('2^37','2^60')
        yield 'Fine'+mod,s
