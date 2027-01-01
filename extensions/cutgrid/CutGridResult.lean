import CutFastResult
import CutGridN19
import CutGridN20

/-!
# All cuts through twenty free bits
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Theory.KitaevCut.CutBits
open Matrix Finset Set KitaevLimit Theory.KitaevCut.Localization PackedCut Barrier
noncomputable section
variable {n j k i s r m l : ℕ} {a b p h L M e t d : ℤ} {X Y Z : ℕ}

set_option exponentiation.threshold 512

theorem simple20 (hn : n ≤ 20) : Simple n := by
  by_cases h : n ≤ 18
  · exact simple18 h
  rcases (by omega : n = 19 ∨ n = 20) with rfl | rfl
  · exact groupRoot19.simple
  · exact groupRoot20.simple

theorem unique20 (hn : n ≤ 20) : ∃! t : ℝ, 0 < t ∧ (D t n).det = 0 := (simple20 hn).1

theorem derivative20 {t : ℝ} (hn : n ≤ 20) (ht : 0 < t) (hr : (D t n).det = 0)
    {u : Cube n → ℝ} (hu : Good (D t n) u 0) :
    0 < u ⬝ᵥ (direction n *ᵥ u) := (simple20 hn).2 t ht hr u hu


end
end Theory.KitaevCut.CutBits
