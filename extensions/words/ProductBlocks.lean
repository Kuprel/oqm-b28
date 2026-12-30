import ProductCoefficients

/-!
# Positivity of both integer matrices and their columns
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Theory.KitaevCut.Products
open _root_.Theory.KitaevCut.Localization Filter Matrix Join Set KitaevLimit
open scoped Topology Real
noncomputable section

variable {m n k i j : ℕ} {a b r s t c d p : ℝ}

theorem step_next (ht : 0 < t) (n : ℕ) :
    step t (n+1) = (fromBlocks (step t n + (4+4*t) • 1)
      ((2*t) • T n) ((2*t) • T n) (step t n + (4:ℝ) • J n) :
        Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ) := by
  change height t (n+1) • (1 : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ) -
    P t 1 (D t n) (T n) * P t 1 (D t n) (T n) = _
  rw [P_sq (site ht n)]
  unfold step height
  ext (i|i) (j|j) <;> simp only [Matrix.sub_apply,Matrix.smul_apply,
    fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,
    Matrix.add_apply,smul_eq_mul,Nat.cast_succ] <;> by_cases h : i = j <;> simp [Matrix.one_apply,h] <;> ring

theorem left_eq (n : ℕ) : coe.mapMatrix (left n) = (2:ℝ) • step 1 n - step 2 n := by
  rw [lift_step,lift_step]
  module

theorem right_eq (n : ℕ) : coe.mapMatrix (right n) = step 2 n - step 1 n := by
  rw [lift_step,lift_step]
  module

theorem left_next (n : ℕ) :
    coe.mapMatrix (left (n+1)) =
      (fromBlocks (coe.mapMatrix (left n) + (4:ℝ) • 1)
        0 0 (coe.mapMatrix (left n) + (4:ℝ) • J n) :
          Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ) := by
  rw [left_eq,left_eq]
  ext i j
  rw [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  rw [step_next zero_lt_one,step_next (by norm_num : (0:ℝ) < 2)]
  cases i <;> cases j <;> simp <;> ring

theorem right_next (n : ℕ) :
    coe.mapMatrix (right (n+1)) =
      (fromBlocks (coe.mapMatrix (right n) + (4:ℝ) • 1)
        ((2:ℝ) • T n) ((2:ℝ) • T n) (coe.mapMatrix (right n)) :
          Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ) := by
  rw [right_eq,right_eq]
  ext i j
  rw [Matrix.sub_apply]
  rw [step_next zero_lt_one,step_next (by norm_num : (0:ℝ) < 2)]
  cases i <;> cases j <;> simp <;> ring


theorem left_zero : coe.mapMatrix (left 0) = 0 := by
  rw [left_eq]
  simp [step,height,D]
  module

theorem right_zero : coe.mapMatrix (right 0) = (4:ℝ) • 1 := by
  rw [right_eq]
  simp [step,height,D]
  module

theorem one_nn (n : ℕ) (i j : Cube n) : 0 ≤ (1 : Mat n) i j := by
  simp only [Matrix.one_apply]
  split <;> norm_num

theorem left_nn (n : ℕ) (x y : Cube n) :
    0 ≤ coe.mapMatrix (left n) x y := by
  induction n with
  | zero => rw [left_zero]; exact le_rfl
  | succ n ih =>
    rw [left_next]
    cases x with
    | inl i =>
      cases y with
      | inl j => exact add_nonneg (ih i j) (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (one_nn n i j))
      | inr j => exact le_rfl
    | inr i =>
      cases y with
      | inl j => exact le_rfl
      | inr j =>
        exact add_nonneg (ih i j) (mul_nonneg (by norm_num : (0:ℝ) ≤ 4)
          ((site zero_lt_one n).jpos i j))

theorem right_nn (n : ℕ) (x y : Cube n) :
    0 ≤ coe.mapMatrix (right n) x y := by
  induction n with
  | zero => rw [right_zero]; exact mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (one_nn 0 x y)
  | succ n ih =>
    rw [right_next]
    have e (i j : Cube n) := mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
      ((site zero_lt_one n).tpos i j)
    cases x with
    | inl i =>
      cases y with
      | inl j => exact add_nonneg (ih i j) (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (one_nn n i j))
      | inr j => exact e i j
    | inr i =>
      cases y with
      | inl j => exact e i j
      | inr j => exact ih i j

end
end Theory.KitaevCut.Products
