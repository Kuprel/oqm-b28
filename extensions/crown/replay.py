"""Independently replay the quadratic proof, one module per fresh kernel."""
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from check import library
import os
import subprocess


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path, default=Path('.lake/crown'))
    parser.add_argument('--deps', type=Path, default=Path('.lake'))
    parser.add_argument('--jobs', type=int, default=1)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("jobs must be positive")
    deps = [str(args.out.resolve() / 'out'), *map(str, library(args.deps.resolve()))]
    env = dict(os.environ)
    env['LEAN_NAT_MAX_SIZE'] = '268435456'
    env['LEAN_NUM_THREADS'] = '1'
    env['LEAN_PATH'] = os.pathsep.join([*deps, env['LEAN_PATH']])

    def replay(name):
        res = subprocess.run(['lean', '--run', 'checks/Replay.lean', '--module', name],
                             env=env, text=True, capture_output=True)
        if (res.returncode or res.stderr or 'Kernel replay of '+name+' complete.' not in res.stdout
                or any(flag in res.stdout for flag in ('warning:', 'error:', 'sorryAx'))):
            raise RuntimeError(res.stdout+res.stderr)
        return res.stdout

    with ThreadPoolExecutor(args.jobs) as pool:
        for result in pool.map(replay, (args.out / 'modules.txt').read_text().splitlines()):
            print(result, end='', flush=True)


if __name__ == "__main__":
    main()
