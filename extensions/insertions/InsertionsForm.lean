import EscapeWindow

/-! Nonnegative matrices with bounded row and column sums. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.Insertions
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Duo FirstHit Escape
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
open Polynomial

variable {s d : ℝ} {A B : Table n} {x y : Config n → ℝ}

def Positive (A : Table n) := ∀ u v, 0 ≤ A u v
def rows (A : Table n) (d : ℝ) := ∀ u, (∑ v, A u v) ≤ d

theorem order_vec (h : Positive A) (hxy : x ≤ y) : A *ᵥ x ≤ A *ᵥ y := by
  intro u
  exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hxy v) (h u v)

theorem positive_vec (h : Positive A) (hx : 0 ≤ x) : 0 ≤ A *ᵥ x := by
  intro u
  exact Finset.sum_nonneg fun v _ => mul_nonneg (h u v) (hx v)

theorem positive_mul (h : Positive A) (hb : Positive B) : Positive (A*B) := by
  intro u v
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg fun w _ => mul_nonneg (h u w) (hb w v)

theorem positive_pow (h : Positive A) (k : ℕ) : Positive (A^k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    intro u v
    rw [Matrix.one_apply]
    split <;> norm_num
  | succ k ih => rw [pow_succ]; exact positive_mul ih h

theorem rows_mul {a b : ℝ} (h : Positive A) (ha : rows A a) (hb : rows B b) (hp : 0 ≤ b) :
    rows (A*B) (a*b) := by
  intro u
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ v, A u v * b := by
      refine Finset.sum_le_sum fun v _ => ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hb v) (h u v)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (ha u) hp

theorem norm_nn (x : Config n → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem row_squares (h : rows A d) (x : Config n → ℝ) :
    (∑ u, ∑ v, A u v * (x u*x u)) ≤ d * (x ⬝ᵥ x) := by
  rw [dotProduct,Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (h u) (mul_self_nonneg _)

theorem form_bound (h : Positive A) (ha : rows A d) (hb : rows Aᵀ d) (x y : Config n → ℝ) :
    2 * (x ⬝ᵥ A *ᵥ y) ≤ d*(x ⬝ᵥ x + y ⬝ᵥ y) := by
  rw [mul_add]
  refine le_trans ?_ (add_le_add (row_squares ha x) (row_squares hb y))
  conv_rhs => rhs; rw [Finset.sum_comm]
  simp only [mulVec,dotProduct,Finset.mul_sum,← Finset.sum_add_distrib,transpose_apply]
  refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
  linarith only [mul_nonneg (h u v) (sq_nonneg (x u-y v))]

end
end Theory.KitaevPauli.Ring.Insertions
