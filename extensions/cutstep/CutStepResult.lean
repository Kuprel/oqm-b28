import CutPlusResult
import CutStepN23

/-!
# All signed cuts through twenty-three free bits
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Theory.KitaevCut.CutBits
open Matrix Finset Set KitaevLimit Theory.KitaevCut.Localization PackedCut Barrier
noncomputable section
variable {n : ℕ}

theorem simple23 (hn : n ≤ 23) : Simple n := by
  by_cases h : n ≤ 22
  · exact simple22 h
  have e : n = 23 := by omega
  subst n
  exact groupRoot23.simple

theorem unique23 (hn : n ≤ 23) : ∃! t : ℝ, 0 < t ∧ (D t n).det = 0 := (simple23 hn).1

theorem derivative23 {t : ℝ} (hn : n ≤ 23) (ht : 0 < t) (hr : (D t n).det = 0)
    {u : Cube n → ℝ} (hu : Good (D t n) u 0) :
    0 < u ⬝ᵥ (direction n *ᵥ u) := (simple23 hn).2 t ht hr u hu

end
end Theory.KitaevCut.CutBits
