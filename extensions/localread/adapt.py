"""Specialize the local end tests to the radii used at 0.12940 and 0.12943."""
from pathlib import Path
import re

PARTS = ("ends", "multiplier", "resolvent", "endcharge", "derivative", "formtest", "automata")


def variants(ext, extra=None):
    files = {}
    for part in PARTS:
        root = (extra or {}).get(part, ext / part)
        for src in sorted(root.glob("Renewal*.lean")):
            if not src.stem.endswith("Audit"):
                if src.stem in files:
                    raise ValueError(src.stem)
                files[src.stem] = src
    out = {}

    def add(name):
        if name == "RenewalTreePoint" or name in out:
            return
        text = files[name].read_text()
        text = text.replace("import RenewalFormClaim", "import RenewalFormBridge")
        text = text.replace("import RenewalReaderClaim", "import RenewalReaderPacket")
        for dep in re.findall(r"^import (Renewal\w+)", text, re.M):
            add(dep)
        out[name] = text.replace("Renewal", "Inset").replace("1.0125", "1.01175").replace("1.01325", "1.0125")

    add("RenewalReaderBasis")
    # The interval product proof already has a module named InsetJointPair.
    def rename(value):
        return value.replace("InsetJointPair", "InsetReaderJointPair")

    return {rename("Inset" + k[7:]): rename(v) for k, v in out.items()}


def write(ext, dest, extra=None):
    data = variants(ext, extra)
    dest.mkdir(parents=True, exist_ok=True)
    for name, text in data.items():
        (dest / (name + ".lean")).write_text(text)
    return list(data)
