import WeakBondTest
import SpliceProduct

/-! Separate a signed cut into two arms of arbitrary lengths. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.WeakArm
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p h q : ℝ} {u v w : V n} {K c b : ℝ}


open Turn MarkedOverlap WeakBond Splice
variable {x : V m} {y : V n}


theorem skip_at (x x' : Cube m) (i j : Bool) (y y' : Cube n) :
    skip (n+1+m) m (pack n m (x,i,y)) (pack n m (x',j,y')) =
      L m x x' * ((1 : Bit) i j * T n y y') := by
  induction m generalizing i j with
  | zero =>
    have h : x = x' := Subsingleton.elim (α := Unit) x x'
    subst x'
    have e : L 0 x x = 1 := Matrix.one_apply_eq _
    rw [e]
    cases i <;> cases j <;> simp [pack,skip]
  | succ m ih =>
    rcases x with x|x <;> rcases x' with x'|x' <;>
      simp only [pack_inl,pack_inr,skip,OneField.pad,L,
        fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,
        Matrix.zero_apply,Matrix.neg_apply,zero_mul] <;>
      erw [ih]
    cases i <;> cases j <;> simp

theorem cut (t : ℝ) (m n : ℕ) :
    link t 0 (n+1+m) m =
      box (arm t m) X (1 : Mat n) + box (1 : Mat m) Z (other t n) := by
  have e : skip (n+1+m) m = box (L m) 1 (T n) := by
    ext a b
    obtain ⟨⟨x,i,y⟩,rfl⟩ := (pack n m).surjective a
    obtain ⟨⟨x',j,y'⟩,rfl⟩ := (pack n m).surjective b
    rw [skip_at,box_at]
  rw [link,sub_zero,one_smul,e,d_join,sub_add_cancel]
  rfl

theorem square (t : ℝ) (m n : ℕ) :
    link t 0 (n+1+m) m * link t 0 (n+1+m) m =
      box (arm t m * arm t m) 1 (1 : Mat n) +
      box (1 : Mat m) 1 (other t n * other t n) := by
  simp only [cut,add_mul,mul_add,box_mul,X_sq,Z_sq,ZX,box_neg,one_mul,mul_one]
  abel

theorem negative (ht : 0 < t) (m n : ℕ) :
    Neg (link t 0 (n+1+m) m * link t 0 (n+1+m) m) := by
  obtain ⟨_,h⟩ := has_site ht m
  have hn := (other_site ht n).2.1
  rw [square]
  intro a b hab
  obtain ⟨⟨x,i,y⟩,rfl⟩ := (pack n m).surjective a
  obtain ⟨⟨x',j,y'⟩,rfl⟩ := (pack n m).surjective b
  rw [Matrix.add_apply,box_at,box_at]
  by_cases hi : i = j
  · subst j
    rw [Matrix.one_apply_eq,one_mul,one_mul]
    by_cases hx : x=x'
    · subst x'
      have hne : y ≠ y' := by intro hy; subst y'; contradiction
      rw [Matrix.one_apply_eq,Matrix.one_apply_ne hne,mul_zero,zero_add,one_mul]
      exact hn _ _ hne
    · rw [Matrix.one_apply_ne hx,zero_mul,add_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (h.neg _ _ hx) (nn_one _ _ _)
  · rw [Matrix.one_apply_ne hi]
    simp

end
end Theory.KitaevCut.WeakArm
