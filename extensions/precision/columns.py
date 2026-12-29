"""Produce separate obligations for disjoint column ranges."""
from extensions.trial.data import HEADER, witness

PRELUDE = """
open Theory.KitaevCut.Trial
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
"""


def generate(w, width, namespace="FineTrial"):
    n, kg, kr, a, b, z = [w[t] for t in ("n", "kg", "kr", "a", "b", "z")]
    basic = witness(w, namespace)
    data = HEADER.replace('import TrialSound', 'import TrialSlice')
    data += basic.split('theorem gram_pos')[0] + f'end {namespace}\n'
    name = f'{namespace}Data'
    yield name, data

    head = PRELUDE + f'namespace {namespace}\n'
    tail = f'\nend {namespace}\n'
    imports = ''
    checks = ''
    for p, q in (("pos","neg"), ("neg","pos")):
        names = []
        for symbol, digits, k, expr in (('Gram',256,kg,p+'.gram'),
            ('Residual',800,kr,f'({p}.residual {q} {a} {b} {z})')):
            step = min(n, width * (3 if digits==256 else 1))
            proof = []
            params = f'{n} {k}'
            for i in range(0,n,step):
                j = min(i+step,n)
                module = namespace+p.capitalize()+symbol+str(i)
                statement = f'{p}_{symbol}_{i}'
                result = f'(E.shifted {n} {k} {expr})'
                body = f"""
theorem {statement} : E.RangeBound {params} {i} {j}
    {result} :=
  E.piece {digits} _ _ _ _ _ (by decide) (by decide +kernel) (by decide +kernel)
"""
                proof.append(statement)
                imports += f'import {module}\n'
                yield module, f'import {name}\n'+head+body+tail
            term = proof.pop()
            while proof:
                term = f'(E.join {proof.pop()} {term})'
            names.append(term)
        checks += f"""
theorem checked_{p} : Ink.Checked {p} {q} {n} {a} {b} {z} :=
  Ink.sliced {p} {q} {n} (kg := {kg}) (kr := {kr}) (by norm_num)
    {names[0]}
    {names[1]}
"""
    yield namespace+'Bound', imports+head+checks+'\ntheorem result'+basic.split('theorem result')[1]
