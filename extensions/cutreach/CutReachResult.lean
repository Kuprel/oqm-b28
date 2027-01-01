import CutReachN25

/-!
# The signed cut with twenty-five free bits
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

namespace Theory.KitaevCut.CutBits
open Matrix Finset Set KitaevLimit Theory.KitaevCut.Localization PackedCut Barrier
noncomputable section

theorem simple25 : Simple 25 := groupRoot25.simple

theorem unique25 : ∃! t : ℝ, 0 < t ∧ (D t 25).det = 0 := simple25.1

theorem derivative25 {n : ℕ} (hn : n = 25) {t : ℝ} (ht : 0 < t) (hr : (D t n).det = 0)
    {u : Cube n → ℝ} (hu : Good (D t n) u 0) :
    0 < u ⬝ᵥ (direction n *ᵥ u) := by
  have h : Simple n := hn.symm ▸ simple25
  exact h.2 t ht hr u hu

end
end Theory.KitaevCut.CutBits
