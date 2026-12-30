import ProductBlocks

/-!
# The two faces with one zero index hold at all lengths
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Theory.KitaevCut.Products
open _root_.Theory.KitaevCut.Localization Filter Matrix Join Set KitaevLimit
open scoped Topology Real
noncomputable section

variable {m n k i j : ℕ} {a b r s t c d p : ℝ}

theorem row_nn (n m i : ℕ) (x : Cube n) : 0 ≤ up (row n m i) x := by
  induction m generalizing i x with
  | zero =>
    rw [row_zero]
    split
    · simp [up,Pi.single_apply,coe]
      split <;> norm_num
    · rw [up_zero]; exact le_rfl
  | succ m ih =>
    rw [row_next,up_add,up_vec,Pi.add_apply]
    apply add_nonneg
    · exact Finset.sum_nonneg fun y _ => mul_nonneg (left_nn n x y) (ih i y)
    split
    · rw [up_zero]; exact le_rfl
    · rw [up_vec]
      exact Finset.sum_nonneg fun y _ => mul_nonneg (right_nn n x y) (ih (i-1) y)

theorem vac_form (n : ℕ) (x : Cube n) : 0 ≤ form n (vac n) x := by
  induction n with
  | zero => simp [form,direction_zero,D]; linarith
  | succ n ih =>
    rw [form,Matrix.sub_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply]
    cases x with
    | inl i =>
      by_cases h : vac n = i
      · subst i; erw [ite_eq_left rfl]; simpa [form,vac,D,P,direction_succ,Matrix.one_apply] using ih (vac n)
      have hh : vac (n+1) ≠ Sum.inl i := fun e => h (Sum.inl.inj e)
      rw [ite_eq_right hh]
      simpa [form,vac,D,P,direction_succ,Matrix.one_apply,h] using ih i
    | inr i =>
      simpa [form,vac,D,P,direction_succ,Matrix.one_apply] using one_nn n (vac n) i

theorem left_vac (n : ℕ) (x : Cube n) :
    coe.mapMatrix (left n) x (vac n) = (4*(n:ℝ)) * (1 : Mat n) x (vac n) := by
  induction n with
  | zero => rw [left_zero]; simp
  | succ n ih =>
    rw [Matrix.one_apply,left_next,vac]
    cases x with
    | inl i =>
      simp only [fromBlocks_apply₁₁,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
        Nat.cast_succ,ih]
      by_cases h : i = vac n
      · subst i; erw [ite_eq_left rfl,Matrix.one_apply_eq]; ring
      have hh : (Sum.inl i : Cube (n+1)) ≠ Sum.inl (vac n) := fun e => h (Sum.inl.inj e)
      erw [ite_eq_right hh]
      erw [Matrix.one_apply_ne h]; ring
    | inr i => simp

theorem row_edge (n m : ℕ) :
    up (row n m 0) = (4*(n:ℝ))^m • Pi.single (vac n) 1 := by
  induction m with
  | zero =>
    ext x
    simp [row_zero,up,Pi.single_apply,coe]
  | succ m ih =>
    rw [row_next,ite_eq_left rfl,add_zero,up_vec,ih,mulVec_smul,mulVec_single_one,pow_succ,
      mul_smul]
    congr 1
    ext x
    rw [Matrix.col_apply,left_vac]
    simp [Matrix.one_apply,Pi.single_apply]


theorem entry_swap (n m k i j : ℕ) : entry n m k i j = entry n k m j i := by
  have h : (entry n m k i j : ℝ) = (entry n k m j i : ℝ) := by
    rw [lift_entry,lift_entry,symm_dot (form_symm n),dotProduct_comm]
  exact_mod_cast h

theorem edge (n m k j : ℕ) : 0 ≤ entry n m k 0 j := by
  have h : 0 ≤ (entry n m k 0 j : ℝ) := by
    rw [lift_entry,row_edge,smul_dotProduct,single_dotProduct,smul_eq_mul,one_mul]
    apply mul_nonneg (by positivity)
    exact Finset.sum_nonneg fun x _ => mul_nonneg (vac_form n x) (row_nn n k j x)
  exact_mod_cast h

/-- Only ordered pairs strictly inside the two faces need to be checked. -/
theorem interior_iff (n : ℕ) :
    Profile n ↔ ∀ m k i j : ℕ, 0 < i → i ≤ m → i ≤ j → j ≤ k → 0 ≤ entry n m k i j := by
  constructor
  · exact fun h m k i j _ hi _ hj => h m k i j hi hj
  intro h m k i j hi hj
  rcases i with _|i
  · exact edge n m k j
  rcases j with _|j
  · rw [entry_swap]; exact edge n k m _
  rcases le_total (i+1) (j+1) with h₁|h₁
  · exact h m k _ _ (Nat.succ_pos _) hi h₁ hj
  · rw [entry_swap]
    exact h k m _ _ (Nat.succ_pos _) hj h₁ hi

end
end Theory.KitaevCut.Products
