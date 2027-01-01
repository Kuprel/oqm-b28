import CutNextResult
import CutPlusN22

/-!
# All signed cuts through twenty-two free bits
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Theory.KitaevCut.CutBits
open Matrix Finset Set KitaevLimit Theory.KitaevCut.Localization PackedCut Barrier
noncomputable section
variable {n : ℕ}

theorem simple22 (hn : n ≤ 22) : Simple n := by
  by_cases h : n ≤ 21
  · exact simple21 h
  have e : n = 22 := by omega
  subst n
  exact groupRoot22.simple

theorem unique22 (hn : n ≤ 22) : ∃! t : ℝ, 0 < t ∧ (D t n).det = 0 := (simple22 hn).1

theorem derivative22 {t : ℝ} (hn : n ≤ 22) (ht : 0 < t) (hr : (D t n).det = 0)
    {u : Cube n → ℝ} (hu : Good (D t n) u 0) :
    0 < u ⬝ᵥ (direction n *ᵥ u) := (simple22 hn).2 t ht hr u hu

end
end Theory.KitaevCut.CutBits
