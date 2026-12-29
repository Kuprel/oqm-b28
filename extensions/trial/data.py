"""Write the integer witness to Lean. The two tests per sector run in the kernel."""
import gzip
import json
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent


def read(path):
    return json.loads(gzip.decompress(path.read_bytes()))


def code(rows, bits):
    """Offset binary, packed in small blocks of rows."""
    n = len(rows[0])
    if len(rows) > 8:
        m = len(rows) // 2
        return f"(joinRows {m} {code(rows[:m], bits)}\n    {code(rows[m:], bits)})"
    packed = 0
    for row in reversed(rows):
        if len(row) != n:
            raise ValueError("wrong row length")
        for value in reversed(row):
            digit = value + 2**bits
            if type(value) is not int or not 0 <= digit < 2**(bits+1):
                raise ValueError("invalid matrix entry")
            packed = (packed << (bits+1)) + digit
    return f"(row {n*(bits+1)} (nat_lit 0x{packed:x}))"


HEADER = """import TrialSound

open Theory.KitaevCut Theory.KitaevCut.Block Theory.KitaevCut.Cert Theory.KitaevCut.Trial
set_option maxRecDepth 20480
set_option maxHeartbeats 50000000

private def joinRows (m : ℕ) (a b : Code) (i : ℕ) : ℕ :=
  cond (Nat.blt i m) (a i) (b (Nat.sub i m))
"""


def witness(w, namespace):
    n, kg, kr, a, b, z = [w[t] for t in ("n", "kg", "kr", "a", "b", "z")]
    if not all(type(x) is int and 0 < x for x in (n, kg, kr, a, b, z)):
        raise ValueError("expected positive integers")
    r = Fraction(b, 2*b+a)
    alpha = f"({r.numerator}/{r.denominator})"

    def block(name, t):
        return f"""
def {name} : Ink where
  a := {code(t['a'], 106)}
  b := {code(t['b'], 106)}
  y := {code(t['y'], 112)}
"""

    def tests(p, q):
        return f"""
theorem gram_{p} : E.ok 256 {n} {kg}
    (E.shifted {n} {kg} {p}.gram) = true := by decide +kernel

theorem residual_{p} : E.ok 800 {n} {kr}
    (E.shifted {n} {kr} ({p}.residual {q} {a} {b} {z})) = true := by decide +kernel

theorem checked_{p} : Ink.Checked {p} {q} {n} {a} {b} {z} :=
  Ink.check {p} {q} {n} (kg := {kg}) (kr := {kr}) (by norm_num)
    (by decide +kernel) gram_{p} (by decide +kernel) residual_{p}
"""

    return f"""
namespace {namespace}
{block("pos", w["even"])}{block("neg", w["odd"])}{tests("pos", "neg")}{tests("neg", "pos")}
theorem result : Theory.KitaevLimit.densityE {alpha} ≤ {alpha}^2/2*({z}/2^106) := by
  simpa using Ink.bound pos neg {n} (α := {alpha}) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) checked_pos checked_neg

end {namespace}
"""
