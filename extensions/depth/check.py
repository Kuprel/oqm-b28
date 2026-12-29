#!/usr/bin/env python3
"""Check the new interval after the count proof with Lean 4.38."""

import os
import sys
from argparse import ArgumentParser
from pathlib import Path
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT))
from extensions.count import check as prior  # noqa: E402
from extensions.depth import layout, normalized  # noqa: E402


class Writer(prior.certificates.Writer):
    def write(self, name, imports, body, *extra):
        if name.endswith("Good"):
            # The last wrapper in the submission assumes the shorter word length.
            # Keep the full Good theorem. DepthNodes applies our longer padding lemma.
            body, marker, _ = body.partition(f"theorem {name[:-4]}_node :")
            if not marker:
                raise ValueError(f"missing node wrapper in {name}")
        body = body.replace("cfg.rowOK", "cfg.sharper.rowOK").replace("Spec.cellOK", "DepthSpec.cellOK")
        if name.endswith("TableConstants"):
            tight = prior.tables.pack([78643]*200)
            body += f"def tight : ℕ := {tight:#x}\n"
            body += "theorem tight_eq : tight = pk (fun _ => 78643) 200 := by decide +kernel\n"
        if "TableRange" in name and not name.endswith("TableRange0"):
            body = body.replace(" p) cap)", " p) tight)")
        if name.endswith("Tables"):
            body = body.replace("cap_ok high_eq cap_eq", "tight_cap_ok high_eq tight_eq")
            body = body.replace("dnu, cQ, c12", "dnu, innerCost, cQ, c12")
        super().write(name, imports, body, *extra)


def node(build, name):
    writer = Writer(build.out)
    read = prior.certificates.read
    with patch.object(prior.certificates, "read", lambda key: read(key, HERE)):
        generate = prior.certificates.cut if name.startswith("W") else prior.certificates.noise
        generate(writer, name)
    for module in writer.names:
        build.module(module)


def library(build, cfg):
    write = prior.write_module

    def adapt(b, name, text):
        write(b, name, layout.adapt(name, text))

    def read(key):
        return prior.certificates.read(key, prior.HERE if key == "N066" else HERE)

    with patch.object(prior, "read", read), patch.object(prior, "reach", cfg):
        with patch.object(prior, "write_module", adapt):
            prior.library(build, cfg)
        writer = Writer(build.out)
        prior.table_files(writer, cfg)
        for name in writer.names:
            build.module(name)


def main():
    from extensions.depth.bands import profiles, inputs
    bands = profiles()
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--out", type=Path, default=ROOT / ".lake" / "depth")
    parser.add_argument("--count", type=Path, default=ROOT / ".lake" / "count")
    parser.add_argument("--resume", action="store_true")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("at least one job is required")
    base = ROOT / ".lake" / "theorem1" / "out"
    count = args.count.resolve() / "out"
    previous = [count / (name + ".olean") for name in ("CountRows", "ReachBracket")]
    current = []
    for name in inputs(bands):
        if name.endswith("062"):
            previous.append(base / (name + "Good.olean"))
        elif name.endswith(("066", "068")):
            previous.append(count / (name + "Good.olean"))
        else:
            current.append(name)
    for obj in [base / "ProofAudit.olean", *previous]:
        if not obj.is_file():
            raise SystemExit(f"Missing {obj}. Build the submission and extensions/count first.")
    os.environ["LEAN_PATH"] = os.pathsep.join([str(count), str(base), os.environ["LEAN_PATH"]])
    build = prior.configure(args.out.resolve(), args.jobs, args.resume)
    build.copy(HERE / "InnerGaps.lean")
    layout.add(build)
    prior.write_module(build, "DepthLevel", layout.level())
    build.copy(HERE / "Normalization.lean")
    prior.write_module(build, "DepthCore", normalized.core())
    prior.write_module(build, "DepthSlope", normalized.slope())
    prior.write_module(build, "DepthRows", normalized.rows())
    build.jobs["DepthRows"].inputs.append(previous[0])
    build.copy(HERE / "RightGrid.lean")
    for name in current:
        node(build, name)
    interp = (HERE / "DepthInterpolate.lean").read_text()
    for cfg in bands:
        library(build, cfg)
        name = cfg.NAME
        prior.write_module(build, name+"Interpolate", interp.replace("Depth", name))
        build.copy(HERE / f"{name}Nodes.lean")
        build.jobs[name+"Nodes"].inputs.extend(previous[2:])
    for name in ("DepthInterval", "DepthWindow", "DepthBracket"):
        build.copy(HERE / f"{name}.lean", again=True)
    build.jobs["DepthInterval"].inputs.append(previous[1])
    build.run()
    (build.out / "modules.txt").write_text("".join(k + "\n" for k in build.jobs))


if __name__ == "__main__":
    main()
