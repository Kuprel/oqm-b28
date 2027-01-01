import CutSeqLarge

/-!
# All cuts through sixteen free bits
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000000
set_option Elab.async false

namespace Theory.KitaevCut.CutBits
noncomputable section

open Matrix KitaevLimit Theory.KitaevCut.Localization

theorem simple16 {n : ℕ} (hn : n ≤ 16) : Simple n := by
  by_cases h : n ≤ 1
  · exact initial h
  have lo : 2 ≤ n := by omega
  interval_cases n
  · exact root2.simple
  · exact root3.simple
  · exact root4.simple
  · exact root5.simple
  · exact root6.simple
  · exact root7.simple
  · exact root8.simple
  · exact root9.simple
  · exact root10.simple
  · exact root11.simple
  · exact root12.simple
  · exact root13.simple
  · exact root14.simple
  · exact root15.simple
  · exact root16.simple

theorem unique16 {n : ℕ} (hn : n ≤ 16) :
    ∃! t : ℝ, 0 < t ∧ (D t n).det = 0 := (simple16 hn).1

theorem derivative16 {n : ℕ} (hn : n ≤ 16) {t : ℝ} (ht : 0 < t) (hr : (D t n).det = 0)
    {u : Cube n → ℝ} (hu : Good (D t n) u 0) :
    0 < u ⬝ᵥ (direction n *ᵥ u) := (simple16 hn).2 t ht hr u hu

end
end Theory.KitaevCut.CutBits
