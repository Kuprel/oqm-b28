import InsertionsRows

/-! Bound a sum of operators that stop at their first marked step. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.Insertions
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Duo FirstHit Escape
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
open Polynomial

variable {s d : ℝ} {A B : Table n} {x y : Config n → ℝ}

def first (s : ℝ) (n k : ℕ) : Table n :=
  ∑ j ∈ Finset.range k, mat 0 n ^ j * marks s n

theorem pos_first (hs : 0 ≤ s) (n k : ℕ) : Positive (first s n k) := by
  intro u v
  rw [first,Matrix.sum_apply]
  exact Finset.sum_nonneg fun j _ =>
    positive_mul (positive_pow (pos_mat le_rfl n) j) (pos_marks hs n) u v

theorem rows_pow (n k : ℕ) : rows (mat 0 n ^ k) 1 := by
  induction k with
  | zero =>
    intro u
    simp [Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ]
    simpa only [mul_one] using rows_mul (positive_pow (pos_mat le_rfl n) k) ih
      (row_zero n) zero_le_one

theorem rows_sum (F : ℕ → Table n) (h : ∀ j, rows (F j) d) (k : ℕ) :
    rows (∑ j ∈ Finset.range k, F j) (k*d) := by
  intro u
  simp only [Matrix.sum_apply]
  rw [Finset.sum_comm]
  have e := Finset.sum_le_card_nsmul (Finset.range k) _ _ (fun j _ => h j u)
  rw [Finset.card_range,nsmul_eq_mul] at e
  exact e

theorem rows_first (hs : 0 ≤ s) (n k : ℕ) : rows (first s n k) (k*(3*s)) := by
  unfold first
  refine rows_sum _ (fun j => ?_) _
  simpa only [one_mul] using rows_mul (positive_pow (pos_mat le_rfl n) j)
    (rows_pow n j) (row_marks hs n) (by positivity)

theorem cols_first (hs : 0 ≤ s) (n k : ℕ) : rows (first s n k)ᵀ (k*(3*s)) := by
  simp only [first,transpose_sum,transpose_mul,transpose_pow,symmetric,sym_marks]
  refine rows_sum _ (fun j => ?_) _
  simpa only [mul_one] using rows_mul (pos_marks hs n) (row_marks hs n)
    (rows_pow n j) zero_le_one

theorem first_step (s : ℝ) (n k : ℕ) :
    first s n (k+1) = marks s n + mat 0 n * first s n k := by
  unfold first
  rw [Finset.sum_range_succ',Finset.mul_sum]
  simp only [pow_zero,one_mul,pow_succ' (mat 0 n),mul_assoc,add_comm]

theorem first_dot (s : ℝ) (n k : ℕ) (x : Config n → ℝ) :
    singles n ⬝ᵥ first s n k *ᵥ x = Escape.visits 0 n k ⬝ᵥ marks s n *ᵥ x := by
  rw [first,sum_mulVec,dotProduct_sum,Escape.visits,sum_dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mulVec_mulVec,dotProduct_mulVec (singles n),← mulVec_transpose,transpose_pow,symmetric]

end
end Theory.KitaevPauli.Ring.Insertions
