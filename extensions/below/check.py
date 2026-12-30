"""Build and replay the below-0.47 result from the B28 project root."""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile

import prepare
import runner

HERE = Path(__file__).resolve().parent
EXPECTED = "[propext, Classical.choice, Quot.sound]"


def audit(root, work, env, name):
    source = HERE / (name + ".lean")
    keys = re.findall(r"^#print axioms (\S+)$", source.read_text(encoding="utf-8"), re.M)
    if not keys or len(keys) != len(set(keys)):
        raise ValueError("Incomplete name list")
    text = runner.launch(["lean", "-j1", str(source)], root, env, work / "log" / name)
    lines = re.sub(r",\n +", ", ", text).strip().splitlines()
    target = [f"'{key}' depends on axioms: {EXPECTED}" for key in keys]
    if target != lines:
        raise RuntimeError(f"Unexpected axioms in {name}\n{text[:1500]}")
    print(text, end="", flush=True)


def bracket(root, work, env):
    """Combine with the independently checked lower certificate if available."""
    env = dict(env)
    paths = [root / ".lake" / folder / "out" for folder in ("rise", "floor", "theorem1")]
    env["LEAN_PATH"] += os.pathsep + os.pathsep.join(map(str, paths))
    conclusion(root, work, env, "InsetRidgeBracket", "AuditBracket")


def conclusion(root, work, env, key, name):
    file = HERE / (key + ".lean")
    runner.launch(["lean", "-j1", "-R", str(HERE), "-o", str(work / "out" / (key + ".olean")),
                   str(file)], root, env, work / "log" / (key + ".build"))
    text = runner.launch(["lean", "-s65536", "--run", "checks/Replay.lean", "--module", key],
                         root, env, work / "log" / (key + ".replay"))
    if f"Kernel replay of {key} complete." not in text:
        raise RuntimeError(f"Incomplete replay for {key}")
    audit(root, work, env, name)


def report(work, names):
    stats = Counter()
    for name in names:
        path = work / "log" / (name + ".replay")
        text = path.read_text(encoding="utf-8")
        m = re.search(r"Distinct constants (\d+)\. Unsafe or partial entries (\d+)\.", text)
        v = re.search(r"Verified (\d+) declaration types in the replayed kernel environment", text)
        if not m or not v or int(v[1]) + int(m[2]) != int(m[1]) or f"Kernel replay of {name} complete." not in text:
            raise RuntimeError(f"Invalid replay record for {name}")
        other = re.findall(r"^Outside kernel replay \(unsafe or partial\): (.*)$", text, re.M)
        if len(other) != int(m[2]):
            raise RuntimeError(f"Missing compiler records for {name}")
        stats["modules"] += 1
        stats["declarations"] += int(v[1])
        stats["skipped"] += int(m[2])
    msg = (f"Replayed {stats['modules']} modules and verified {stats['declarations']} "
           f"declaration types. Unsafe or partial entries {stats['skipped']}.")
    (work / "log" / "summary.txt").write_text(msg + "\n", encoding="utf-8", newline="\n")
    print(msg, flush=True)
    return stats


def previous(work, graph, replay):
    """Resume only the completed steps of a trusted local build."""
    record = work / "log" / ("replay.tsv" if replay else "build.tsv")
    keys = set()
    if record.exists():
        for row in record.read_text(encoding="utf-8").splitlines():
            name, elapsed = row.split("\t")
            if name not in graph or name in keys or float(elapsed) < 0:
                raise ValueError(f"Invalid build record for {name}")
            if not replay and not set(graph[name]).issubset(keys):
                raise ValueError(f"Missing prerequisite for {name}")
            if not (work / "out" / (name + ".olean")).is_file():
                raise ValueError(f"Missing object file for {name}")
            if replay:
                log = (work / "log" / (name + ".replay")).read_text(encoding="utf-8")
                if f"Kernel replay of {name} complete." not in log:
                    raise ValueError(f"Missing replay for {name}")
            keys.add(name)
    return keys


def run(root, work, args):
    work.mkdir(parents=True, exist_ok=True)
    if not args.resume and any(work.iterdir()):
        raise ValueError("Use a fresh work directory, or --resume for a trusted previous run")
    print(f"Working in {work}", flush=True)
    marker = work / "inputs.sha256"
    h = hashlib.sha256()
    for name in ("sources.json", "witness.json", "tables.json"):
        h.update((HERE / name).read_bytes())
    h.update((root / "lean-toolchain").read_bytes())
    if args.resume and marker.read_text(encoding="utf-8").strip() != h.hexdigest():
        raise ValueError("The proof inputs or toolchain changed. Use a fresh work directory.")
    graph = prepare.required_sources(root, work)
    if len(graph) != 3101 or list(graph)[-1] != "InsetWaveResult":
        raise ValueError("Unexpected theorem dependency closure")
    if args.sources_only:
        return
    data = work / "data"
    data.mkdir(exist_ok=True)
    if args.resume:
        prepare.verify_data(data)
    else:
        prepare.prepare_data(data)
        marker.write_text(h.hexdigest() + "\n", encoding="utf-8", newline="\n")
    if args.inputs_only:
        return
    print(subprocess.check_output(["lean", "--version"], text=True, encoding="utf-8").strip(), flush=True)
    check = runner.Run(root, work, graph, args.jobs, args.reserve)
    check.phase(False, previous(work, graph, False))
    conclusion(root, work, check.env, "B28Quantitative", "Audit")
    check.phase(True, previous(work, graph, True))
    report(work, graph)
    if args.bracket:
        bracket(root, work, check.env)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--work", type=Path, help="Keep the results in this initially empty directory")
    ap.add_argument("--resume", action="store_true", help="Use a trusted local --work directory")
    ap.add_argument("--bracket", action="store_true", help="Also check with the lower proof from RiseTotal")
    ap.add_argument("--jobs", type=int, default=int(os.environ.get("B28_WORKERS", 1)))
    ap.add_argument("--reserve", type=float, default=0, help="Free memory target in GiB on Linux")
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument("--sources-only", action="store_true", help="Only check the source list and hashes")
    mode.add_argument("--inputs-only", action="store_true", help="Only check the sources and binary witnesses")
    args = ap.parse_args()
    if args.jobs < 1 or args.reserve < 0:
        ap.error("Use at least one worker and a nonnegative reserve")
    if args.resume and args.work is None:
        ap.error("--resume needs an existing --work directory")
    if args.bracket and (args.sources_only or args.inputs_only):
        ap.error("--bracket requires a full run")
    if hasattr(os, "nice"):
        os.nice(max(0, 19 - os.nice(0)))
    for key in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
        os.environ[key] = "1"
    root = Path.cwd().resolve()
    if not (root / "checks/Replay.lean").is_file():
        ap.error("Run from the B28 project root")
    if args.work:
        run(root, args.work.resolve(), args)
    else:
        with tempfile.TemporaryDirectory(prefix="b28-below-") as d:
            run(root, Path(d), args)


if __name__ == "__main__":
    main()
