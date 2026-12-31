"""Recreate the input files for the window point proof and check their hashes."""
from __future__ import annotations

import hashlib
import importlib.util
import io
import json
import lzma
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def digest(file):
    with file.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def under(root, relative):
    child = (root / relative).resolve()
    if not child.is_relative_to(root.resolve()) or child == root.resolve():
        raise ValueError(f"Path outside the working directory {child}")
    return child


def read_list(name):
    return json.loads((HERE / (name + ".json")).read_text(encoding="utf-8"))


def module(path):
    spec = importlib.util.spec_from_file_location(path.stem, path)
    lib = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(lib)
    return lib


def required_sources(root, work):
    """Expand the batched tests and the existing coefficient specializations."""
    sources = read_list("sources")
    if len({key.casefold() for key in sources}) != len(sources):
        raise ValueError("Module names must be unique on case-insensitive file systems")
    dest = work / "src"
    dest.mkdir(exist_ok=True)
    subprocess.run([sys.executable, "-B", "-I", str(HERE / "support.py"), str(dest)],
                   cwd=root, check=True)
    batches = set()
    for item in sorted({p for p, _, _ in sources.values() if p.endswith('.txt')}):
        parent = root if item.startswith("extensions/") else HERE
        text = under(parent, item).read_text(encoding="utf-8")
        body = re.split(r"^-- begin module (\w+)\n", text, flags=re.MULTILINE)
        if body.pop(0) or len(body) % 2:
            raise ValueError(f"Bad batch layout in {item}")
        for key, raw in zip(body[::2], body[1::2], strict=True):
            if item.startswith("extensions/") and (key not in sources or sources[key][0] != item):
                continue
            if key in batches or sources[key][0] != item:
                raise ValueError(f"Inconsistent batch index for {key}")
            batches.add(key)
            (dest / (key + ".lean")).write_text(raw, encoding="utf-8", newline="\n")
    graph = {}
    for key, (path, expected, _) in sources.items():
        if not re.fullmatch(r'\w+', key):
            raise ValueError(key)
        target = dest / (key + ".lean")
        if path.endswith('.txt'):
            if key not in batches:
                raise ValueError(f"Missing batch {key}")
        elif path != "generate":
            parent = root if path.startswith('extensions/') else HERE
            # Git can check out CRLF even when the committed source uses LF.
            target.write_bytes(under(parent, path).read_bytes().replace(b"\r\n", b"\n"))
        if digest(target) != expected:
            raise ValueError(f"Lean source mismatch for {key}")
        imports = re.findall(r"^import ([\w.]+)", target.read_text(encoding="utf-8"), re.MULTILINE)
        deps = [p for p in imports if p in sources]
        if any(d not in graph for d in deps):
            raise ValueError(f"Unexpected dependency order at {key}")
        graph[key] = deps
    if set(p.stem for p in dest.glob("*.lean")) != set(graph):
        raise ValueError("Unexpected Lean file in the source directory")
    print(f"Verified {len(graph)} Lean source files", flush=True)
    return graph


def unpack(group, destination):
    """Decode one XZ stream split across the listed files."""
    stream = bytearray()
    for name, expected in group["blocks"]:
        block = under(HERE / "witness", name).read_bytes()
        if hashlib.sha256(block).hexdigest() != expected:
            raise ValueError(f"Corrupt archive block {name}")
        stream.extend(block)
    with lzma.open(io.BytesIO(stream)) as f:
        for name, size, expected in group["files"]:
            path = under(destination, name)
            path.parent.mkdir(parents=True, exist_ok=True)
            h = hashlib.sha256()
            remaining = size
            with path.open("wb") as out:
                while remaining:
                    chunk = f.read(min(remaining, 4 << 20))
                    if not chunk:
                        raise ValueError(f"Short read for {name}")
                    remaining -= len(chunk)
                    h.update(chunk)
                    out.write(chunk)
            if h.hexdigest() != expected:
                raise ValueError(f"Unpacked data mismatch for {name}")
        if f.read(1):
            raise ValueError("Unconsumed data in archive")


def table_index():
    index = read_list("tables") | read_list("support")
    for key, archive in read_list("witness").items():
        if not key.startswith('point'):
            for file, size, sha in archive["files"]:
                if file in index:
                    raise ValueError(f"Repeated witness {file}")
                index[file] = [size, sha]
    wanted = {s for _, _, files in read_list("sources").values() for s in files}
    if wanted != set(index):
        raise ValueError("Different lists of witness files")
    return index


def verify_data(work):
    index = table_index()
    for file, (size, sha) in index.items():
        f = under(work, file)
        if f.stat().st_size != size or digest(f) != sha:
            raise ValueError(f"Changed input {file}")
    print(f"Verified {len(index)} binary witnesses with {sum(x[0] for x in index.values())} bytes",
          flush=True)


def prepare_data(root, work):
    subprocess.run([sys.executable, "-B", "-I", str(HERE / "support.py"), str(work / "base"),
                    "--inputs"], cwd=root, check=True)
    tables = module(HERE / "tables.py")
    for key, group in read_list("witness").items():
        unpack(group, work)
        print(f"Unpacked {key}", flush=True)
    manifest = read_list("tables")
    done = tables.expand(work, manifest, destination=work)
    if done != set(manifest):
        raise ValueError("Unexpected generated tables", sorted(done ^ set(manifest)))
    verify_data(work)

