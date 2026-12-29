"""Adapt the twenty-level certificate to the two noise coordinates."""
from extensions.depth.layout import adapt
from extensions.count.check import replace


def held(text, cfg):
    text = adapt("CreditHeld", text).replace("import DepthCut", "import CreditBlock")
    text = text.replace('cut_pairD', 'credit_pair')
    text = replace(text, ' + 5*d + 12*e^2', ' + 5*d')
    text = text.replace('12*e^2', '13*e^2')
    text = replace(text, ' - d0*(800-((i:ℝ)+1)))', ' - d0*(800-((i:ℝ)+1)) + credit e (s+871*b+i) x)')
    extra = """  extra : ∀ {s B M : ℕ}, 4 ≤ s → s+871*B+16 = M → ∀ {b : ℕ}, b < B →
    (chain (1+e) (by linarith) M).Noise
      (fun k x => ∑ i : Fin 800, |emp (s+871*b+i) 12 x - emp (s+871*b+i) 12 ((chain (1+e) (by linarith) M).σ k x : ℕ)|)
      (fun x => 800*((nuq₁:ℝ) + dnu₁*blkD s B b x) + cQ₁ +
        ∑ i : Fin 800, credit e (s+871*b+i) x * emp (s+871*b+i) 12 x) CQ"""
    data = ''.join(f'def {k} : ℚ := {v}\n' for k, v in zip(('nuq₁','dnu₁','cQ₁'), cfg.PLUS))
    text = replace(text, 'def innerCost', data+'\ndef innerCost')
    text = replace(text, '  nC :', extra+'\n  nC :')
    text = replace(text, ' : HeldN e he where', '\n  (h' + extra.strip() + ') : HeldN e he where\n  extra := hextra')
    return text


def constants(text):
    i = text.index("def E₀")
    return ('import CreditHeld\n\nnamespace Theory.KitaevCut.Count.Credit\n\n'
            + text[i:text.index('namespace NumW', i)]+'end Theory.KitaevCut.Count.Credit\n')
