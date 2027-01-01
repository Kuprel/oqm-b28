import SiteProofSign
import CutTestInteger

/-!
# Exact lower bounds on the transposed directed field
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevCut.SiteProof
open Matrix Filter Set Join KitaevLimit OneField Split TiltField Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i m : ℕ} {t a r s p : ℝ}

open PackedCut CutBits

noncomputable def lower : ∀ n, ℕ → (Cube n → ℤ) → (Cube n → ℤ) → Cube n → ℤ
  | 0,_,_,_ => 0
  | _+1,0,l,_ => Sum.elim (l ∘ Sum.inr) 0
  | n+1,i+1,l,r => Sum.elim
      (lower n i (l ∘ Sum.inl) (r ∘ Sum.inl))
      (fun x => - lower n i (r ∘ Sum.inr) (l ∘ Sum.inr) x)

theorem first (n : ℕ) (u : Cube (n+1) → ℝ) :
    (raise (n+1) 0)ᵀ *ᵥ u = Sum.elim (u ∘ Sum.inr) 0 := by
  change Cube n ⊕ Cube n → ℝ at u
  change (fromBlocks (0 : Mat n) (0 : Mat n) (1 : Mat n) (0 : Mat n))ᵀ *ᵥ u = _
  rw [fromBlocks_transpose,fromBlocks_mulVec]
  simp
  rfl

theorem later (n i : ℕ) (u : Cube (n+1) → ℝ) :
    (raise (n+1) (i+1))ᵀ *ᵥ u = Sum.elim
     ((raise n i)ᵀ *ᵥ (u ∘ Sum.inl))
     (-((raise n i)ᵀ *ᵥ (u ∘ Sum.inr))) := by
  change Cube n ⊕ Cube n → ℝ at u
  change (fromBlocks (raise n i) 0 0 (-(raise n i)))ᵀ *ᵥ u = _
  rw [fromBlocks_transpose,fromBlocks_mulVec]
  simp [Matrix.neg_mulVec]
  rfl

theorem bound {l r : Cube n → ℤ} {u : Cube n → ℝ}
    (h : ∀ x, (l x : ℝ) ≤ u x ∧ u x ≤ (r x : ℝ)) (x : Cube n) :
    (lower n i l r x : ℝ) ≤ ((raise n i)ᵀ *ᵥ u) x ∧
    ((raise n i)ᵀ *ᵥ u) x ≤ (lower n i r l x : ℝ) := by
  induction n generalizing i with
  | zero => simp [raise,lower]
  | succ n ih =>
    cases i with
    | zero =>
      rw [first]
      cases x with
      | inl x => exact h (Sum.inr x)
      | inr x => simp [lower]
    | succ i =>
      rw [later]
      cases x with
      | inl x =>
        exact ih (i := i) (u := u ∘ Sum.inl) (l := l ∘ Sum.inl)
          (r := r ∘ Sum.inl) (fun z => h (Sum.inl z)) x
      | inr x =>
        have v := ih (i := i) (u := u ∘ Sum.inr) (l := l ∘ Sum.inr)
          (r := r ∘ Sum.inr) (fun z => h (Sum.inr z)) x
        simp only [lower,Sum.elim_inr,Int.cast_neg,Pi.neg_apply]
        exact ⟨neg_le_neg v.2,neg_le_neg v.1⟩

theorem diagonal (a : Cube n → ℤ) (x : Cube n) :
    (lower n i a a x : ℝ) = ((raise n i)ᵀ *ᵥ vec a) x := by
  have h := bound (i := i) (l := a) (r := a) (u := vec a) (fun _ => ⟨le_rfl,le_rfl⟩) x
  exact le_antisymm h.1 h.2

end
end Theory.KitaevCut.SiteProof
