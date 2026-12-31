"""Verify the synthesis of periodic, cut, and grid bounds."""
from __future__ import annotations

import argparse
from importlib.util import module_from_spec, spec_from_file_location
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = Path.cwd()
EXT = ROOT / "extensions"
sys.path.insert(0, str(EXT / "neighborhood"))
import check as near  # noqa: E402

LAKE = ("theorem1", "floor", "rise", "count", "depth", "lift", "credit",
        "band", "front", "arc", "peak", "field", "localized", "twin", "interval98")
PROOFS = ("B28Failure", "B28Squares", "B28Verified")


def groups():
    spec = spec_from_file_location("mesh", EXT / "mesh/check.py")
    mesh = module_from_spec(spec)
    spec.loader.exec_module(mesh)
    # The six surface modules are already built and replayed by interference.
    return (("single", mesh.BASE), ("survival", mesh.SURVIVAL),
            ("pathgap", mesh.PATHGAP), ("central", mesh.CENTRAL),
            ("frontier", mesh.FRONTIER), ("probe", mesh.PROBE),
            ("tilt", mesh.TILT), ("mesh", mesh.MODULES))


def checked_base(path, name):
    src = path / "out" / (name + ".olean")
    if not src.is_file():
        raise ValueError(f"Missing {src}")
    near.check_replay((path / "log" / (name + ".replay")).read_text(), name)
    return src.parent


def verify(folder, args):
    out = folder / "out"
    log = folder / "log"
    prior = [ROOT / ".lake" / k / "out" for k in LAKE]
    for p in prior:
        if not p.is_dir():
            raise ValueError(f"Build {p.parent.name} first")
    near.check_base("certified", args.work)
    prior.extend((args.work / "out", checked_base(args.neighborhood, "OpenBracket43"),
                  checked_base(args.interference, "CrossWindow")))
    out.mkdir(parents=True)
    log.mkdir()
    env = near.runner.env_for(folder)
    env["LEAN_PATH"] = os.pathsep.join([str(out), *map(str, prior), env["LEAN_PATH"]])

    def run(tag, *opts):
        result = subprocess.run(["lean", "-j1", *map(str, opts)], env=env, cwd=ROOT,
                                text=True, encoding="utf-8", stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT)
        text = result.stdout
        (log / tag).write_text(text, encoding="utf-8", newline="\n")
        if result.returncode or "warning:" in text or "sorryAx" in text:
            raise RuntimeError(f"{tag} failed\n{text}")
        return text

    def build(source, name):
        print("Checking", name, flush=True)
        run(name + ".build", "-R", source, "-o", out / (name + ".olean"),
            source / (name + ".lean"))

    def replay(names, record):
        count = 0
        lines = []
        for name in names:
            text = run(name + ".replay", "--run", ROOT / "checks/Replay.lean",
                       "--module", name)
            count += near.check_replay(text, name)
            lines.append(text)
        result = (f"Replayed {len(names)} modules and verified {count} declaration types. "
                  "No skipped entries.\n")
        (log / record).write_text("".join(lines) + result, encoding="utf-8", newline="\n")
        print(result, end="", flush=True)

    print(subprocess.check_output(["lean", "--version"], text=True).strip(), flush=True)
    deps = []
    for subdir, names in groups():
        for name in names:
            build(EXT / subdir, name)
            deps.append(name)
    replay(deps, "dependencies.log")
    for name in PROOFS:
        build(HERE, name)
    audit = HERE / "B28Audit.lean"
    expected = re.findall(r"^#print axioms (\S+)", audit.read_text(), re.M)
    actual = run("axioms.txt", "-R", HERE, audit)
    if len(set(expected)) != 17 or actual.splitlines() != [
            f"'{key}' depends on axioms: {near.STANDARD}" for key in expected]:
        raise ValueError(f"Unexpected axiom audit\n{actual}")
    print(f"Audited {len(expected)} statements.", flush=True)
    replay(PROOFS, "replay.log")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--work", type=Path, required=True, help="Trusted certified proof directory")
    ap.add_argument("--neighborhood", type=Path, required=True,
                    help="Output of neighborhood/check.py --base certified --bracket")
    ap.add_argument("--interference", type=Path, required=True,
                    help="Output of interference/check.py --base certified")
    ap.add_argument("--out", type=Path, help="New directory to retain objects and logs")
    args = ap.parse_args()
    if args.out:
        if args.out.exists():
            ap.error("Choose a new output directory")
        verify(args.out.resolve(), args)
    else:
        with tempfile.TemporaryDirectory(prefix="b28-synthesis-") as work:
            verify(Path(work), args)


if __name__ == "__main__":
    main()
