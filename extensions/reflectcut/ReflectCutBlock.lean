import KinkTest

/-!
# Block rules for the signed charge and the two ends
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevCut.ReflectCut
open Kink Matrix Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i m : ℕ} {t a r s p : ℝ}

abbrev lo (x : V (n+1)) : V n := x ∘ Sum.inl
abbrev hi (x : V (n+1)) : V n := x ∘ Sum.inr

theorem by_parts {x y : V (n+1)} (a : lo x = lo y) (b : hi x = hi y) : x = y := by
  funext z
  cases z with
  | inl i => exact congrFun a i
  | inr i => exact congrFun b i

theorem Dlo (t : ℝ) (x : V (n+1)) :
    lo (D t (n+1) *ᵥ x) = D t n *ᵥ lo x + t • hi x := by
  change Cube n ⊕ Cube n → ℝ at x
  change (P t 1 (D t n) (T n) *ᵥ x) ∘ Sum.inl = _
  rw [P,fromBlocks_mulVec,Sum.elim_comp_inl,one_mul,smul_mulVec,one_mulVec]
  rfl

theorem Dhi (t : ℝ) (x : V (n+1)) :
    hi (D t (n+1) *ᵥ x) = t • lo x - (D t n *ᵥ hi x + (2:ℝ) • (T n *ᵥ hi x)) := by
  change Cube n ⊕ Cube n → ℝ at x
  change (P t 1 (D t n) (T n) *ᵥ x) ∘ Sum.inr = _
  rw [P,fromBlocks_mulVec,Sum.elim_comp_inr,one_mul,smul_mulVec,one_mulVec,
    sub_mulVec,neg_mulVec,smul_mulVec,← neg_add',sub_eq_add_neg]
  rfl

theorem Tlo (x : V (n+1)) : lo (T (n+1) *ᵥ x) = hi x := by
  change Cube n ⊕ Cube n → ℝ at x
  change ((fromBlocks 0 1 1 0 : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ) *ᵥ x) ∘ Sum.inl = _
  rw [fromBlocks_mulVec,Sum.elim_comp_inl,zero_mulVec,zero_add,one_mulVec]
  rfl

theorem Thi (x : V (n+1)) : hi (T (n+1) *ᵥ x) = lo x := by
  change Cube n ⊕ Cube n → ℝ at x
  change ((fromBlocks 0 1 1 0 : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ) *ᵥ x) ∘ Sum.inr = _
  rw [fromBlocks_mulVec,Sum.elim_comp_inr,zero_mulVec,add_zero,one_mulVec]
  rfl

theorem Llo (x : V (n+1)) : lo (L (n+1) *ᵥ x) = L n *ᵥ lo x := by
  change Cube n ⊕ Cube n → ℝ at x
  change ((fromBlocks (L n) 0 0 (-L n) : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ)
    *ᵥ x) ∘ Sum.inl = _
  rw [fromBlocks_mulVec,Sum.elim_comp_inl,zero_mulVec,add_zero]
  rfl

theorem Lhi (x : V (n+1)) : hi (L (n+1) *ᵥ x) = -(L n *ᵥ hi x) := by
  change Cube n ⊕ Cube n → ℝ at x
  change ((fromBlocks (L n) 0 0 (-L n) : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ)
    *ᵥ x) ∘ Sum.inr = _
  rw [fromBlocks_mulVec,Sum.elim_comp_inr,zero_mulVec,zero_add,neg_mulVec]
  rfl

end
end Theory.KitaevCut.ReflectCut
