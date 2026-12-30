"""Schedule the Lean modules in dependency order and replay every module."""
from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from pathlib import Path
import os
import re
import subprocess
import time

import prepare


def env_for(work):
    env = os.environ.copy()
    env["LEAN_NUM_THREADS"] = "1"
    env["LEAN_NAT_MAX_SIZE"] = "268435456"
    extra = [str(Path(s).resolve()) for s in env.get("LEAN_PATH", "").split(os.pathsep) if s]
    env["LEAN_PATH"] = os.pathsep.join([str(work / "out")] + extra)
    return env


def launch(command, folder, env, record):
    result = subprocess.run(command, cwd=folder, env=env, text=True, encoding="utf-8",
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    record.write_text(result.stdout, encoding="utf-8", newline="\n")
    if result.returncode or re.search(r"\berror:|\bsorryAx\b", result.stdout, re.I):
        raise RuntimeError(f"Failed with code {result.returncode}, see {record}\n" +
                           result.stdout[-1600:])
    return result.stdout


def available_memory():
    path = Path("/proc/meminfo")
    if path.exists():
        m = re.search(r"MemAvailable:\s+(\d+)", path.read_text(encoding="utf-8"))
        if m:
            return int(m[1]) / 1048576
    return float("inf")


class Run:
    def __init__(self, root, work, graph, jobs, reserve=0):
        self.root = root
        self.work = work
        self.graph = graph
        self.sources = prepare.read_list("sources")
        self.env = env_for(work)
        self.jobs = jobs
        self.reserve = reserve
        self.out = work / "out"
        self.src = work / "src"
        self.log = work / "log"
        for p in (self.out, self.log):
            p.mkdir(exist_ok=True)
        self.depth = {}
        for name in reversed(graph):
            value = 1 + self.depth.setdefault(name, 0)
            for key in graph[name]:
                self.depth[key] = max(value, self.depth.get(key, 0))

    def execute(self, name, replay):
        start = time.monotonic()
        if replay:
            command = ["lean", "-s65536", "--run", "checks/Replay.lean", "--module", name]
            text = launch(command, self.root, self.env, self.log / (name + ".replay"))
            if f"Kernel replay of {name} complete." not in text:
                raise RuntimeError(f"Incomplete kernel replay for {name}")
        else:
            files = self.sources[name][2]
            cwd = self.work / "data"
            if files:
                group = files[0].split("/")[0]
                if any(not x.startswith(group + "/") for x in files):
                    raise ValueError(f"Mixed data groups in {name}")
                cwd = cwd / group
            target = self.out / (name + ".olean")
            command = ["lean", "-j1", "-R", str(self.src), "-o", str(target),
                       str(self.src / (name + ".lean"))]
            launch(command, cwd, self.env, self.log / (name + ".build"))
            if not target.is_file():
                raise RuntimeError(f"Missing build output for {name}")
        return time.monotonic() - start

    def ready(self, name):
        return True

    def phase(self, replay=False, previous=()):
        label = 'replay' if replay else 'build'
        done = set(previous)
        todo = set(self.graph) - done
        jobs = {}
        start = time.monotonic()
        log = self.log / (label + ".tsv")
        with ThreadPoolExecutor(max_workers=self.jobs) as pool, log.open("a", encoding="utf-8", newline="\n") as report:
            while todo or jobs:
                if jobs:
                    ready, _ = wait(jobs, timeout=3, return_when=FIRST_COMPLETED)
                    for f in ready:
                        name, _ = jobs.pop(f)
                        dt = f.result()
                        done.add(name)
                        print(f"{name}\t{dt:.3f}", file=report, flush=True)
                        if len(done) % 20 == 0 or len(done) == len(self.graph):
                            print(f"{label} {len(done)}/{len(self.graph)}, {time.monotonic()-start:.0f}s",
                                  flush=True)
                limit = self.jobs
                control = self.work / "workers"
                if control.is_file():
                    limit = min(limit, max(1, int(control.read_text(encoding="utf-8"))))
                if self.reserve and jobs:
                    new = sum(time.monotonic() - born < 25 for name, born in jobs.values())
                    limit = min(limit, len(jobs) + max(0, int(
                        (available_memory() - self.reserve) / 10) - new))
                if len(jobs) >= limit:
                    continue
                candidates = [n for n in todo if (replay or all(
                    d in done for d in self.graph[n])) and self.ready(n)]
                if not candidates and not jobs and todo:
                    raise RuntimeError(f"No remaining module is ready, including {min(todo)}")
                candidates.sort(key=lambda n: (-self.depth[n], n))
                for n in candidates[:limit-len(jobs)]:
                    todo.remove(n)
                    jobs[pool.submit(self.execute, n, replay)] = (n, time.monotonic())
        if done != set(self.graph):
            raise RuntimeError(f"Incomplete {label}")
        print(f"Completed {label} of {len(done)} modules in {time.monotonic()-start:.1f}s",
              flush=True)

