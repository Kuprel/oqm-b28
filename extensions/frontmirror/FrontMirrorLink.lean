import MirrorSiteTest
import PrefixPythagoras

/-!
# A link on the two first-bit branches
-/

set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace Theory.KitaevCut.FrontMirror
open ReflectCut Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization Prefix
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p : ℝ}

theorem fields (n i : ℕ) : spin n i = OneField.spin n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => rw [spin_next,ih]; rfl

theorem shift (i : ℕ) (x : V (n+1)) :
    lo (link (n+1) i *ᵥ x) =
      (match i with
      | 0 => T n
      | j+1 => link n j) *ᵥ lo x := by
  change Cube n ⊕ Cube n → ℝ at x
  cases i with
  | zero =>
    change ((fromBlocks (T n) 0 0 (T n)) *ᵥ x) ∘ Sum.inl = T n *ᵥ lo x
    rw [fromBlocks_mulVec,Sum.elim_comp_inl,zero_mulVec,add_zero]
    rfl
  | succ i =>
    change ((fromBlocks (link n i) 0 0 (-link n i)) *ᵥ x) ∘ Sum.inl = link n i *ᵥ lo x
    rw [fromBlocks_mulVec,Sum.elim_comp_inl,zero_mulVec,add_zero]
    rfl

theorem head_lo (x : V (n+1)) :
    lo (link (n+1) 0 *ᵥ x) = T n *ᵥ lo x := shift 0 x

theorem head_hi (x : V (n+1)) :
    hi (link (n+1) 0 *ᵥ x) = T n *ᵥ hi x := by
  change Cube n ⊕ Cube n → ℝ at x
  change ((fromBlocks (T n) 0 0 (T n)) *ᵥ x) ∘ Sum.inr = _
  rw [fromBlocks_mulVec,Sum.elim_comp_inr,zero_mulVec,zero_add]
  rfl

theorem step_lo (i : ℕ) (x : V (n+1)) :
    lo (link (n+1) (i+1) *ᵥ x) = link n i *ᵥ lo x := shift _ x

theorem step_hi (i : ℕ) (x : V (n+1)) :
    hi (link (n+1) (i+1) *ᵥ x) = -(link n i *ᵥ hi x) := by
  change Cube n ⊕ Cube n → ℝ at x
  change ((fromBlocks (link n i) 0 0 (-link n i)) *ᵥ x) ∘ Sum.inr = _
  rw [fromBlocks_mulVec,Sum.elim_comp_inr,zero_mulVec,zero_add,neg_mulVec]
  rfl

end
end Theory.KitaevCut.FrontMirror
