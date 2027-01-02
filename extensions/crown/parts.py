"""Generate consecutive intervals with exact rational bounds."""
from pathlib import Path

from span import HEADER, analyze, pair, q, write

HERE = Path(__file__).resolve().parent


def grid(group):
    return ([460880, 461000] + list(range(461100, 464001, 100)),
            list(range(464000, 467000, 48)) + [467000],
            list(range(467000, 470000, 32)) + [470000],
            list(range(470000, 476191, 24)) + [476191])[group]


def chunks(group):
    ix = grid(group)[:-1]
    if group == 0:
        yield ix[:1]
        ix = ix[1:]
    width = (3, 4, 5, 8)[group]
    for i in range(0, len(ix), width):
        yield ix[i:i+width]


def join(label, items):
    x = items[0][1]
    h = max(t[3] for t in items)
    cost = 0
    prefix = f'\nnamespace {label}\n'
    for i, (name, l, r, ceiling, area) in enumerate(items):
        if i and l != items[i-1][2]:
            raise ValueError('gap in coverage')
        cost += area
        t = f'piece{i}' if i+1 < len(items) else 'bound'
        decl = f'\ntheorem {t} : Tile {q(x)} {q(r)} {q(h)} {q(cost)} :=\n'
        seg = name if h == ceiling else f'({name}.extend (h\' := {q(h)}) (by norm_num) le_rfl)'
        if i == 0:
            decl += f'  {seg}\n'
        else:
            decl += f'  piece{i-1}.join {seg} (by norm_num)\n'
        prefix += decl
    return prefix+f'\nend {label}\n', (label+'.bound', x, items[-1][2], h, cost)


def generate(out, group):
    names = []
    results = []
    for ix in chunks(group):
        name = f'CrownPart{ix[0]}'
        text = HEADER
        items = []
        for k in ix:
            text += write(k)
            l, r, a, b, h, u = analyze(*pair(k))
            items.append((f'CrownAt{k}.segment', l, r, h, u))
        summary, node = join(name, items)
        (out / (name+'.lean')).write_text(text+summary)
        names.append(name)
        results.append(node)
    name = f'CrownGroup{group}'
    text = ''.join(f'import {m}\n' for m in names)
    text += '\nopen Theory.KitaevCut.Trial.Crown\n'
    summary, node = join(name, results)
    (out / (name+'.lean')).write_text(text+summary)
    print(node, flush=True)
    return [*names, name]
