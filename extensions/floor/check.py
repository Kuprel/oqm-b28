"""Compile and replay the extension to 0.46013 after checking Bound46010."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from time import monotonic

from rows import generate

HERE = Path(__file__).resolve().parent
SOURCE = ('FloorRow', 'FloorBound', 'FloorInterval', 'FloorData', 'FloorTotal')


def check(root, work, jobs, prepared):
    base = root / '.lake/theorem1/out'
    if not (base / 'Bound46010.olean').is_file():
        raise SystemExit('First run the Lean lower bound through 46010.')
    work.mkdir(parents=True, exist_ok=True)
    out = work / 'out'
    out.mkdir(exist_ok=True)
    for name in SOURCE:
        source = HERE / (name+'.lean')
        if source != work / source.name:
            shutil.copyfile(source, work / source.name)
    parts = generate(root, work)
    env = os.environ.copy()
    paths = (work / 'out', base, *(Path(x).resolve() for x in env['LEAN_PATH'].split(os.pathsep) if x))
    env['LEAN_PATH'] = os.pathsep.join(map(str, paths))
    env['LEAN_NUM_THREADS'] = '1'
    print(subprocess.check_output(['lean','--version'], text=True).strip(), flush=True)
    data = work / 'data/extrapolated.bin'
    if not prepared:
        subprocess.run([sys.executable, '-B', str(HERE / 'factor.py'), str(root), str(data)], check=True)
    if data.stat().st_size != 9*8192**2:
        raise SystemExit('Bad length of the factor.')
    with data.open('rb') as file:
        print('Gram factor SHA-256', hashlib.file_digest(file,'sha256').hexdigest(), flush=True)

    def run(name, replay):
        action = 'Replay' if replay else 'Check'
        if replay:
            args = ['--run', root / 'checks/Replay.lean', '--module', name]
        else:
            args = ['-o', out / (name+'.olean'), name+'.lean']
        start = monotonic()
        p = subprocess.run(['lean','-j1',*args], cwd=work, env=env,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        (out / (name + ('.replay' if replay else '.log'))).write_text(p.stdout)
        if p.returncode or 'sorryAx' in p.stdout or 'warning:' in p.stdout:
            raise SystemExit(f'{action} failed for {name}, exit {p.returncode}\n{p.stdout[-3000:]}')
        count = 0
        if replay:
            result = re.search(r'Verified (\d+) declaration types', p.stdout)
            if not result or f'Kernel replay of {name} complete.' not in p.stdout:
                raise SystemExit('Missing replay result for '+name)
            count = int(result[1])
        if name == 'FloorTotal' and not replay:
            expected = set(re.findall(r'^#audit_theorem (\S+)', (work / 'FloorTotal.lean').read_text(), re.M))
            actual = set(re.findall(r'^Checked (\S+) with axioms ',p.stdout,re.M))
            if expected != actual or len(actual) != 4:
                raise SystemExit('Incomplete axiom audit')
            print(p.stdout, end='', flush=True)
        print(action, name, f'{monotonic()-start:.1f} s', flush=True)
        return count

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        total = 0
        for replay in (False, True):
            for name in SOURCE[:-1]:
                total += run(name, replay)
            total += sum(pool.map(lambda name: run(name,replay),parts))
            for name in ('FloorRows','FloorTotal'):
                total += run(name, replay)
    print('Replayed', total, 'declarations across', len(SOURCE)+len(parts)+1, 'modules.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jobs',type=int,default=1)
    parser.add_argument('--root',type=Path,default=HERE.parents[1])
    parser.add_argument('--work',type=Path)
    parser.add_argument('--prepared',action='store_true',help='Reuse the factor and check it again in Lean.')
    args = parser.parse_args()
    project = args.root.resolve()
    check(project, (args.work or project/'.lake/floor').resolve(), args.jobs, args.prepared)
