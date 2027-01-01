import ReflectCutPrefix

/-!
# The site operator on the two branches of the reflection
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevCut.MirrorSite
open ReflectCut OneField Kink Matrix Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i m : ℕ} {t a r s p : ℝ}

theorem spin_lo (i : ℕ) (u : V (n+1)) :
    lo (spin (n+1) (i+1) *ᵥ u) = spin n i *ᵥ lo u := by
  change Cube n ⊕ Cube n → ℝ at u
  change ((fromBlocks (spin n i) 0 0 (-spin n i)) *ᵥ u) ∘ Sum.inl = _
  rw [fromBlocks_mulVec,Sum.elim_comp_inl,zero_mulVec,add_zero]
  rfl

theorem spin_hi (i : ℕ) (u : V (n+1)) :
    hi (spin (n+1) (i+1) *ᵥ u) = -(spin n i *ᵥ hi u) := by
  change Cube n ⊕ Cube n → ℝ at u
  change ((fromBlocks (spin n i) 0 0 (-spin n i)) *ᵥ u) ∘ Sum.inr = _
  rw [fromBlocks_mulVec,Sum.elim_comp_inr,zero_mulVec,zero_add,neg_mulVec]
  rfl

theorem spin_dup (h : i ≤ n) (x : V n) :
    spin (n+1) i *ᵥ dup n x = dup n (spin n i *ᵥ x) := by
  induction n generalizing i with
  | zero =>
    have hz : i = 0 := by omega
    rw [hz,OneField.first,OneField.first,Tdup]
  | succ n ih =>
    cases i with
    | zero => rw [OneField.first,OneField.first,Tdup]
    | succ i =>
      apply by_parts
      · rw [spin_lo,dlo,dlo,spin_lo,ih (by omega)]
      · rw [spin_hi,dhi,dhi,spin_hi,ih (by omega),dneg]

theorem spin_alt (h : i ≤ n) (x : V n) :
    spin (n+1) i *ᵥ alt x = -alt (spin n i *ᵥ x) := by
  induction n generalizing i with
  | zero =>
    have hz : i = 0 := by omega
    rw [hz,OneField.first,OneField.first,Talt]
  | succ n ih =>
    cases i with
    | zero => rw [OneField.first,OneField.first,Talt]
    | succ i =>
      apply by_parts
      · change lo _ = -lo (alt (spin (n+1) (i+1) *ᵥ x))
        rw [spin_lo,alo,alo,spin_lo,ih (by omega)]
      · change hi _ = -hi (alt (spin (n+1) (i+1) *ᵥ x))
        rw [spin_hi,ahi,ahi,spin_hi,mulVec_neg,ih (by omega),aneg]

end
end Theory.KitaevCut.MirrorSite
