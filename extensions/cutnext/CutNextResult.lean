import CutGridResult
import CutNextN21

/-!
# All signed cuts through twenty-one free bits
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Theory.KitaevCut.CutBits
open Matrix Finset Set KitaevLimit Theory.KitaevCut.Localization PackedCut Barrier
noncomputable section
variable {n : ℕ}

theorem simple21 (hn : n ≤ 21) : Simple n := by
  by_cases h : n ≤ 20
  · exact simple20 h
  have e : n = 21 := by omega
  subst n
  exact groupRoot21.simple

theorem unique21 (hn : n ≤ 21) : ∃! t : ℝ, 0 < t ∧ (D t n).det = 0 := (simple21 hn).1

theorem derivative21 {t : ℝ} (hn : n ≤ 21) (ht : 0 < t) (hr : (D t n).det = 0)
    {u : Cube n → ℝ} (hu : Good (D t n) u 0) :
    0 < u ⬝ᵥ (direction n *ᵥ u) := (simple21 hn).2 t ht hr u hu

end
end Theory.KitaevCut.CutBits
