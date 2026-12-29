"""Generate 32 groups of 256 one-row proofs using the checked spin packer."""
from pathlib import Path
import sys


def generate(root: Path, directory: Path):
    sys.path.insert(0, str(root / 'checks/spin'))
    from generate import begin, groups, combine
    pred = 'KitaevBatch.Advance.row 13 p w virtualLo lo fastNext'
    names = [f'RisePart{i}' for i in range(32)]
    proved = [f'nextPart{i}' for i in range(32)]
    for i, (name, result) in enumerate(zip(names, proved)):
        with (directory / (name + '.lean')).open('w') as f:
            f.write(begin('RiseData', 460135))
            groups(f, pred, result, 256, 1, 256*i, False)
            f.write('\nend Theory.Batched460135\n')
    with (directory / 'RiseRows.lean').open('w') as f:
        f.write(begin('\nimport '.join(names), 460135))
        f.write(f'\ntheorem rowsNext : every ({pred}) 8192 = true :=\n'
                f'  whole {combine(proved)}\n\nend Theory.Batched460135\n')
    return names


if __name__ == '__main__':
    generate(Path(sys.argv[1]), Path.cwd())
