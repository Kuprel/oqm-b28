"""Use the proved noise format with 54-bit boundary entries and a 15-bit correction."""
from pathlib import Path
from unittest.mock import patch
import re

from extensions.peak import check as peak

ROOT = Path(__file__).resolve().parents[2]

def generate():
    raw = (ROOT / 'Kitaev/Cut/RawN.lean').read_text()
    gate = (ROOT / 'extensions/peak/GateRaw.lean').read_text()
    source = """import GateRaw
import LiftRange

/-! Squared-count tests with room for a larger multiplier at the boundary. -/
set_option autoImplicit false
set_option linter.unusedVariables false
namespace Theory.KitaevCut.Cert
open Finset Block Window

"""
    source += raw[raw.index('structure RawN where'):raw.index('/-- Everything the kernel')]
    source += raw[raw.index('variable {r}'):raw.index('noncomputable def small')]
    source += """def liftNum (r : RawN) : Count.Lift.NumN :=
  ⟨(r.u:ℚ)/r.D, r.νq/2^44, r.dν/2^44, r.νq/2^44, r.c1/2^44, r.c2/2^44⟩

"""
    source += 'variable (r : RawN)\n' + gate[gate.index('def sd :'):]
    source = source.replace('RawN', 'MeshNoise').replace('14 13', '15 14').replace('if_neg', 'ite_eq_right')
    return re.sub(r'52 51(?= (?:44 )?r\.S[LR])', '54 53', source)


class WideWriter(peak.GateWriter):
    def write(self, name, imports, body, *extra):
        if name.endswith('Data'):
            imports = ['MeshNoise', *imports]
        body = body.replace('RawN', 'MeshNoise').replace('14 13', '15 14').replace('if_neg', 'ite_eq_right')
        super().write(name, imports, body, *extra)


def matrices(build, names, folder):
    cert = peak.depth.prior.certificates
    literal = cert.literal

    def wider(matrix, width, shift):
        if (width, shift) == (52, 51) and len(matrix) == 16:
            return literal(matrix, 54, 53)
        if (width, shift) == (14, 13):
            return literal(matrix, 15, 14)
        return literal(matrix, width, shift)

    (build.out / 'MeshNoise.lean').write_text(generate())
    build.module('MeshNoise')
    with patch.object(peak, 'GateWriter', WideWriter), patch.object(cert, 'literal', wider):
        peak.matrices(build, names, folder)
