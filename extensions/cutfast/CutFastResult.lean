import CutFastN17
import CutFastN18

/-!
# All cuts through eighteen free bits
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Theory.KitaevCut.CutBits
open Matrix Finset Set KitaevLimit Theory.KitaevCut.Localization PackedCut Barrier
noncomputable section
variable {n j k i s r m l : ℕ} {a b p h L M e t d : ℤ} {X Y Z : ℕ}

set_option exponentiation.threshold 512

theorem simple18 (hn : n ≤ 18) : Simple n := by
  by_cases h : n ≤ 16
  · exact simple16 h
  rcases (by omega : n = 17 ∨ n = 18) with rfl | rfl
  · exact root17.simple
  · exact root18.simple

theorem unique18 (hn : n ≤ 18) : ∃! t : ℝ, 0 < t ∧ (D t n).det = 0 := (simple18 hn).1

theorem derivative18 {t : ℝ} (hn : n ≤ 18) (ht : 0 < t) (hr : (D t n).det = 0)
    {u : Cube n → ℝ} (hu : Good (D t n) u 0) :
    0 < u ⬝ᵥ (direction n *ᵥ u) := (simple18 hn).2 t ht hr u hu


end
end Theory.KitaevCut.CutBits
