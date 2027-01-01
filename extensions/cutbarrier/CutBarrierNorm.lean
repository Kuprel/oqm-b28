import CutBarrierRoot

/-!
# Uniform bounds for the signed direction and charge
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Theory.KitaevCut.Barrier
open Matrix Finset Set KitaevLimit Theory.KitaevCut.Localization
noncomputable section
variable {n : ℕ} {a b c d e s t k r : ℝ} {u v w z y : Cube n → ℝ}

variable {M : ℝ}

theorem dir_le (hu : ∀ i, |u i| ≤ M) (i : Cube n) :
    |(direction n *ᵥ u) i| ≤ (n+1:ℝ)*M := by
  induction n with
  | zero =>
    rw [direction_zero,one_mulVec]
    simpa using hu i
  | succ n ih =>
    change |((fromBlocks (direction n) 1 1 (-(direction n))) *ᵥ
      (u : Cube n ⊕ Cube n → ℝ)) i| ≤ _
    erw [fromBlocks_mulVec]
    cases i with
    | inl i =>
      simp only [Sum.elim_inl,one_mulVec,Pi.add_apply,Nat.cast_succ]
      refine (abs_add_le _ _).trans ?_
      have hh : ∀ j, |(u ∘ Sum.inl) j| ≤ M := fun j => hu (.inl j)
      exact (add_le_add (ih hh i) (hu (.inr i))).trans (by linarith)
    | inr i =>
      simp only [Sum.elim_inr,one_mulVec,neg_mulVec,Pi.add_apply,Pi.neg_apply,Nat.cast_succ]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg]
      have hh : ∀ j, |(u ∘ Sum.inr) j| ≤ M := fun j => hu (.inr j)
      exact (add_le_add (hu (.inl i)) (ih hh i)).trans (by linarith)

theorem swap_le (hu : ∀ i, |u i| ≤ M) (i : Cube n) :
    |(T n *ᵥ u) i| ≤ M := by
  cases n with
  | zero => rw [T,one_mulVec]; exact hu i
  | succ n =>
    change |(fromBlocks (0 : Matrix (Cube n) (Cube n) ℝ) 1 1 0 *ᵥ (u : Cube n ⊕ Cube n → ℝ)) i| ≤ _
    erw [fromBlocks_mulVec]
    cases i with
    | inl i => simp only [Sum.elim_inl,zero_mulVec,one_mulVec,zero_add]; exact hu (.inr i)
    | inr i => simp only [Sum.elim_inr,zero_mulVec,one_mulVec,add_zero]; exact hu (.inl i)

theorem zero_le_bound (hM : 0 ≤ M) (hu : ∀ i, |u i| ≤ M) (i : Cube n) :
    |(D 0 n *ᵥ u) i| ≤ 2*(n+1:ℝ)*M := by
  induction n with
  | zero =>
    rw [D,smul_mulVec,one_mulVec]
    simp
    linarith [hu i]
  | succ n ih =>
    change |(P 0 1 (D 0 n) (T n) *ᵥ (u : Cube n ⊕ Cube n → ℝ)) i| ≤ _
    erw [P,fromBlocks_mulVec]
    cases i with
    | inl i =>
      simp only [Sum.elim_inl,mul_zero,zero_smul,zero_mulVec,add_zero,Nat.cast_succ]
      exact (ih (u := u ∘ Sum.inl) (fun j => hu (.inl j)) i).trans (by linarith)
    | inr i =>
      simp only [Sum.elim_inr,mul_zero,zero_smul,zero_mulVec,zero_add,Nat.cast_succ,
        neg_mulVec,sub_mulVec,smul_mulVec,Pi.smul_apply,Pi.neg_apply,Pi.sub_apply,smul_eq_mul]
      refine (abs_sub _ _).trans ?_
      rw [abs_neg,abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
      have h : ∀ j, |(u ∘ Sum.inr) j| ≤ M := fun j => hu (.inr j)
      exact (add_le_add (ih h i) (mul_le_mul_of_nonneg_left (swap_le h i)
        (show (0:ℝ) ≤ 2 by norm_num))).trans (by linarith)

theorem cut_le (ht : |t| ≤ 1) (hM : 0 ≤ M) (hu : ∀ i, |u i| ≤ M) (i : Cube n) :
    |(D t n *ᵥ u) i| ≤ 3*(n+1:ℝ)*M := by
  rw [affine t 0,sub_zero,add_mulVec,smul_mulVec,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have a := mul_le_mul_of_nonneg_right ht (abs_nonneg ((direction n *ᵥ u) i))
  linarith [dir_le hu i,zero_le_bound hM hu i]

end
end Theory.KitaevCut.Barrier
