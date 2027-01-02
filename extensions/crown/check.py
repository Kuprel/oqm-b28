"""Generate and check the paired witnesses after the trial, hundred and rise proofs."""
import os
import sys
from argparse import ArgumentParser
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = Path.cwd()
sys.path.insert(0, str(ROOT))
from extensions.count.check import configure  # noqa: E402
from parts import generate  # noqa: E402


def library(deps):
    return [deps / p / 'out' for p in (
        'trial', 'hundred', 'interval98', 'twin', 'localized', 'field', 'peak',
        'arc', 'band', 'front', 'credit', 'lift', 'depth', 'count', 'rise', 'floor', 'theorem1')]


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path, default=ROOT / '.lake/crown')
    parser.add_argument('--deps', type=Path, default=ROOT / '.lake')
    parser.add_argument('--trial', type=Path)
    parser.add_argument('--through-records', action='store_true')
    parser.add_argument('--jobs', type=int, default=1)
    parser.add_argument('--groups', nargs='+', type=int, choices=range(4), default=[0, 1, 2, 3])
    parser.add_argument('--resume', action='store_true')
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error('jobs must be positive')
    previous = library(args.deps.resolve())
    if args.trial is not None:
        previous[0] = args.trial.resolve() / 'out'
    trial = previous[0]
    sound = trial / 'TrialSound.olean'
    if not sound.is_file():
        parser.error(f'Build extensions/trial first. Expected {sound}.')
    os.environ['LEAN_NAT_MAX_SIZE'] = '268435456'
    os.environ['LEAN_PATH'] = os.pathsep.join([*map(str, previous), os.environ.get('LEAN_PATH', '')])
    build = configure(args.out.resolve(), args.jobs, args.resume)
    build.copy(HERE / 'CrownMix.lean')
    build.jobs['CrownMix'].inputs.append(sound)
    build.copy(HERE / 'CrownTile.lean')
    for group in args.groups:
        for name in generate(build.out, group):
            build.module(name)
    if sorted(args.groups) == [0, 1, 2, 3]:
        build.copy(HERE / 'CrownClose.lean')
        build.jobs['CrownClose'].inputs.append(previous[1] / 'HundredBracket.olean')
        build.copy(HERE / 'CrownRecords.lean', again=True)
        if not args.through_records:
            build.copy(HERE / 'CrownTotal.lean', again=True)
            build.jobs['CrownTotal'].inputs.append(previous[-3] / 'RiseTotal.olean')
    build.run()
    (build.out / 'modules.txt').write_text(''.join(n+'\n' for n in build.jobs))


if __name__ == '__main__':
    main()
