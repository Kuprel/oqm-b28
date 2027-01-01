import MarkedOverlapPair

/-!
# Reflection of the string with one skipped parity bit
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.MarkedOverlap
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p : ℝ} {u v : V n}
open BondMoment


noncomputable def skip : (n : ℕ) → ℕ → Mat n
  | 0, _ => 1
  | n+1, 0 => fromBlocks (T n) 0 0 (T n)
  | n+1, i+1 => OneField.pad (skip n i)

theorem skip_start_lo (x : V (n+1)) : lo (skip (n+1) 0 *ᵥ x) = T n *ᵥ lo x := by
  change Cube n ⊕ Cube n → ℝ at x
  change ((fromBlocks (T n) 0 0 (T n)) *ᵥ x) ∘ Sum.inl = _
  rw [fromBlocks_mulVec,Sum.elim_comp_inl,zero_mulVec,add_zero]
  rfl

theorem skip_start_hi (x : V (n+1)) : hi (skip (n+1) 0 *ᵥ x) = T n *ᵥ hi x := by
  change Cube n ⊕ Cube n → ℝ at x
  change ((fromBlocks (T n) 0 0 (T n)) *ᵥ x) ∘ Sum.inr = _
  rw [fromBlocks_mulVec,Sum.elim_comp_inr,zero_mulVec,zero_add]
  rfl

theorem skip_lo (i : ℕ) (x : V (n+1)) :
    lo (skip (n+1) (i+1) *ᵥ x) = skip n i *ᵥ lo x := by
  change Cube n ⊕ Cube n → ℝ at x
  change ((fromBlocks (skip n i) 0 0 (-skip n i)) *ᵥ x) ∘ Sum.inl = _
  rw [fromBlocks_mulVec,Sum.elim_comp_inl,zero_mulVec,add_zero]
  rfl

theorem skip_hi (i : ℕ) (x : V (n+1)) :
    hi (skip (n+1) (i+1) *ᵥ x) = -(skip n i *ᵥ hi x) := by
  change Cube n ⊕ Cube n → ℝ at x
  change ((fromBlocks (skip n i) 0 0 (-skip n i)) *ᵥ x) ∘ Sum.inr = _
  rw [fromBlocks_mulVec,Sum.elim_comp_inr,zero_mulVec,zero_add,neg_mulVec]
  rfl

theorem skip_dup (h : i < n) (x : V n) :
    skip (n+1) i *ᵥ dup n x = dup n (skip n i *ᵥ x) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      apply by_parts
      · rw [skip_start_lo,dlo,dlo,skip_start_lo,Tdup]
      · rw [skip_start_hi,dhi,dhi,skip_start_hi,Tdup]
    | succ i =>
      apply by_parts
      · rw [skip_lo,dlo,dlo,skip_lo,ih (by omega)]
      · rw [skip_hi,dhi,dhi,skip_hi,ih (by omega),dneg]

theorem skip_alt (h : i < n) (x : V n) :
    skip (n+1) i *ᵥ alt x = -alt (skip n i *ᵥ x) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      apply by_parts
      · change lo _ = -lo (alt (skip (n+1) 0 *ᵥ x))
        rw [skip_start_lo,alo,alo,skip_start_lo,Talt]
      · change hi _ = -hi (alt (skip (n+1) 0 *ᵥ x))
        rw [skip_start_hi,ahi,ahi,skip_start_hi,mulVec_neg,Talt]
    | succ i =>
      apply by_parts
      · change lo _ = -lo (alt (skip (n+1) (i+1) *ᵥ x))
        rw [skip_lo,alo,alo,skip_lo,ih (by omega)]
      · change hi _ = -hi (alt (skip (n+1) (i+1) *ᵥ x))
        rw [skip_hi,ahi,ahi,skip_hi,mulVec_neg,ih (by omega),aneg]

theorem skip_back_dup (x : V n) :
    skip (n+1) n *ᵥ dup n x = dup n (L n *ᵥ x) := by
  induction n with
  | zero =>
    apply by_parts
    · rw [skip_start_lo,dlo0,dlo0]; rfl
    · rw [skip_start_hi,dhi0,dhi0]; rfl
  | succ n ih =>
    apply by_parts
    · rw [skip_lo,dlo,dlo,Llo,ih]
    · rw [skip_hi,dhi,dhi,Lhi,ih,dneg]

theorem skip_back_alt (x : V n) :
    skip (n+1) n *ᵥ alt x = alt (L n *ᵥ x) := by
  induction n with
  | zero =>
    apply by_parts
    · rw [skip_start_lo,alo0,alo0]; rfl
    · rw [skip_start_hi,ahi0,ahi0,mulVec_neg]; rfl
  | succ n ih =>
    apply by_parts
    · rw [skip_lo,alo,alo,Llo,ih]
    · rw [skip_hi,ahi,ahi,Lhi,mulVec_neg,ih,aneg]

theorem reflect_skip (h : i < n) (x : V n) :
    walsh n (skip n i *ᵥ x) = skip n (n-1-i) *ᵥ walsh n x := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      rw [Nat.sub_zero,Nat.add_sub_cancel,walsh,walsh,skip_start_lo,skip_start_hi,wT,wT,
        mulVec_smul,mulVec_add,skip_back_dup,skip_back_alt]
    | succ i =>
      have hb : i < n := by omega
      rw [show n+1-1-(i+1) = n-1-i by omega,walsh,walsh,skip_lo,skip_hi,wneg,ih hb,ih hb,
        mulVec_smul,mulVec_add,skip_dup (by omega),skip_alt (by omega),aneg]

end
end Theory.KitaevCut.MarkedOverlap
