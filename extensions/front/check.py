#!/usr/bin/env python3
"""Check the proof at epsilon = 0.084 after extensions/credit."""
import sys
from pathlib import Path
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT))
from extensions.band import check as band  # noqa: E402
from extensions.front import settings, data  # noqa: E402


def lower(text):
    """Use the determinant proof's short-chain estimate on the first six sizes."""
    old = "  refine low_of_chain he (fun ψ hψ => ?_) v"
    i = text.index(old)
    j = text.index("  rcases Nat.lt_or_ge 1000 n", i)
    small = """  rcases Nat.lt_or_ge n 6 with h6 | h6
  · have few : (n:ℝ) ≤ 5 := by exact_mod_cast (by omega : n ≤ 5)
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (dot_self_nonneg v)) (short_lower he n v)
    nlinarith [mul_le_mul_of_nonneg_right few he.le, mul_le_mul_of_nonneg_left
      (show (1:ℝ)-6*e ≤ 1-((n:ℝ)+1)*e by nlinarith) (show 0 ≤ 1-e by linarith)]
  refine low_of_chain he (fun ψ hψ => ?_) v
"""
    return "import Kitaev.Cut.Roots\n" + text[:i] + small + text[j:]


def library(build, cfg, here):
    write = band.prior.write_module

    def adapt(b, name, text):
        write(b, name, lower(text) if name == cfg.NAME+"Final" else text)

    with patch.object(band.prior, "write_module", adapt):
        band.library(build, cfg, here)


def main():
    build, previous = band.configure(settings, __doc__)
    build.copy(HERE / "RawWide.lean")
    data.node(build, "W084", HERE)
    with patch.object(band.depth, "HERE", HERE):
        for name in ("N084", "N084Plus"):
            band.depth.node(build, name)
    library(build, settings, HERE)
    for name in ("FrontNode", "FrontNodes", "FrontBracket"):
        build.copy(HERE / (name+".lean"), again=name == "FrontBracket")
    band.run(build, previous)


if __name__ == "__main__":
    main()
