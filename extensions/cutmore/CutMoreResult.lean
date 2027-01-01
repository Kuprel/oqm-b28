import CutStepResult
import CutMoreN24

/-!
# All signed cuts through twenty-four free bits
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Theory.KitaevCut.CutBits
open Matrix Finset Set KitaevLimit Theory.KitaevCut.Localization PackedCut Barrier
noncomputable section
variable {n : ℕ}

theorem simple24 (hn : n ≤ 24) : Simple n := by
  by_cases h : n ≤ 23
  · exact simple23 h
  have e : n = 24 := by omega
  subst n
  exact groupRoot24.simple

theorem unique24 (hn : n ≤ 24) : ∃! t : ℝ, 0 < t ∧ (D t n).det = 0 := (simple24 hn).1

theorem derivative24 {t : ℝ} (hn : n ≤ 24) (ht : 0 < t) (hr : (D t n).det = 0)
    {u : Cube n → ℝ} (hu : Good (D t n) u 0) :
    0 < u ⬝ᵥ (direction n *ᵥ u) := (simple24 hn).2 t ht hr u hu

end
end Theory.KitaevCut.CutBits
