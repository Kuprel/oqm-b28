import CutBarrierOrder

/-!
# Endpoint inequalities for every square in a parameter interval
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Theory.KitaevCut.Barrier
open Matrix Finset Set KitaevLimit Theory.KitaevCut.Localization
noncomputable section
variable {n : ℕ} {a b c d e s t k r : ℝ} {u v w z y : Cube n → ℝ}

def sqAt (t : ℝ) (v : Cube n → ℝ) (i : Cube n) := ((D t n * D t n) *ᵥ v) i

theorem curve (v : Cube n → ℝ) (i : Cube n) (t : ℝ) :
    sqAt t v i = sqAt 0 v i + t *
      (((D 0 n * direction n + direction n * D 0 n) *ᵥ v) i) +
      t^2 * (n+1:ℝ) * v i := by
  unfold sqAt
  rw [affine t 0,sub_zero]
  simp only [mul_add,add_mul,smul_mul_assoc,mul_smul_comm,direction_sq,
    add_mulVec,smul_mulVec,one_mulVec,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem interpolate (v : Cube n → ℝ) (i : Cube n) (t c d : ℝ) :
    (2*d) * sqAt t v i =
      (c+d-t) * sqAt (c-d) v i + (t-(c-d)) * sqAt (c+d) v i -
        2*d*((d^2 - (t-c)^2)*(n+1:ℝ)*v i) := by
  rw [curve v i t,curve v i (c-d),curve v i (c+d)]
  ring

theorem below {i : Cube n} (hd : 0 < d) (ht : |t-c| < d) (hn : 0 ≤ v i)
    (hl : sqAt (c-d) v i < 0) (hr : sqAt (c+d) v i < 0) :
    sqAt t v i < 0 := by
  have hx := abs_lt.mp ht
  have hw : 0 ≤ d^2 - (t-c)^2 := sub_nonneg.mpr
    (sq_le_sq.mpr (ht.le.trans (le_abs_self d)))
  have hp := mul_neg_of_pos_of_neg (show 0 < c+d-t by linarith) hl
  have hq := mul_neg_of_pos_of_neg (show 0 < t-(c-d) by linarith) hr
  have hz : 0 ≤ 2*d*((d^2 - (t-c)^2)*(n+1:ℝ)*v i) := by positivity
  exact neg_of_mul_neg_right (by linarith [interpolate v i t c d] :
    2*d*sqAt t v i < 0) (by positivity)

theorem above {i : Cube n} (hd : 0 < d) (ht : |t-c| < d) (hn : 0 ≤ v i)
    (hl : d^2 * (n+1:ℝ) * v i < sqAt (c-d) v i)
    (hr : d^2 * (n+1:ℝ) * v i < sqAt (c+d) v i) :
    0 < sqAt t v i := by
  have hx := abs_lt.mp ht
  have hp := mul_lt_mul_of_pos_left hl (show 0 < c+d-t by linarith)
  have hq := mul_lt_mul_of_pos_left hr (show 0 < t-(c-d) by linarith)
  have hz : 0 ≤ 2*d*(t-c)^2*(n+1:ℝ)*v i := by positivity
  have hol : 0 < 2*d * sqAt t v i := by linarith [interpolate v i t c d]
  exact pos_of_mul_pos_right hol (by positivity)

end
end Theory.KitaevCut.Barrier
