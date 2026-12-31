import Kitaev.Cut.Transitions

/-!
# Scalar inequalities for the logarithm of an amplitude ratio
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.LogRatio
open Matrix Finset Set
open scoped Topology
noncomputable section

variable {m n i j k : ℕ} {a b r s t c p q K h z : ℝ}

open Real

theorem exp_three : 17 ≤ exp 3 := by
  rw [show (3:ℝ) = 3 * 1 by norm_num, ← Nat.cast_ofNat (R := ℝ) (n := 3), exp_natCast_mul]
  have p : (27:ℝ)/10 ≤ exp 1 := by linarith [exp_one_gt_d9]
  exact le_trans (by norm_num : (17:ℝ) ≤ (27/10 : ℝ)^3)
    (pow_le_pow_left₀ (by norm_num) p _)

def speed (z : ℝ) := 4 * exp (21*z/2)

theorem speed_pos (z : ℝ) : 0 < speed z := by
  unfold speed
  positivity

theorem high (z a : ℝ) (hb : 0 ≤ b) (hb' : b ≤ 3) :
    (1+21*z-2*a) * (b * exp a) ≤ speed z := by
  have p := mul_le_mul_of_nonneg_right (add_one_le_exp (21*z/2-1/2-a)) (exp_pos a).le
  rw [← exp_add, sub_add_cancel] at p
  have q := mul_le_mul_of_nonneg_right (add_one_le_exp (1/2)) (exp_pos (21*z/2-1/2)).le
  rw [← exp_add, show 1/2 + (21*z/2-1/2) = 21*z/2 by ring] at q
  unfold speed
  linarith only [mul_le_mul_of_nonneg_left p hb,
    mul_le_mul_of_nonneg_right hb' (exp_pos (21*z/2-1/2)).le, q]

theorem low (a : ℝ) (hb : 2 * exp (-3*z) ≤ b) :
    -(b * exp (-a)) ≤ speed z * (a + 27*z/2) := by
  have p := mul_le_mul_of_nonneg_left (add_one_le_exp (-a-27*z/2-1)) (speed_pos z).le
  have q := mul_le_mul_of_nonneg_right hb (exp_pos (-a)).le
  have e := mul_le_mul_of_nonneg_right (add_one_le_exp 1) (exp_pos (21*z/2 + (-a-27*z/2-1))).le
  unfold speed at p
  rw [mul_assoc 4 _ (exp _), ← exp_add] at p
  rw [mul_assoc, ← exp_add] at q
  rw [← exp_add, show 1 + (21*z/2 + (-a-27*z/2-1)) = -3*z + -a by ring] at e
  unfold speed
  linarith only [p,q,e]

theorem self_step (hz : 1 ≤ z) (a : ℝ) (hb : 2 * exp (-3*z) ≤ b) (hb' : b ≤ 3) :
    b * exp a * (-a-a) ≤ b * exp (-a) - b * exp a +
      speed z * (a + 15*z) - 21*z * (b * exp a) - 8 := by
  have sp : 16 ≤ speed z := by
    unfold speed
    linarith [add_one_le_exp (21*z/2)]
  have hp : 0 ≤ b := le_trans (by positivity) hb
  linarith only [high z a hp hb', low a hb, sp, mul_le_mul_of_nonneg_left hz (speed_pos z).le]

theorem other_step (ha : 0 < a) (hc : 0 < c)
    (h : b ≤ r) :
    a * (Real.log c - Real.log a + b) ≤ c - a + r*a := by
  have w := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos (div_pos hc ha)) ha.le
  rw [Real.log_div hc.ne' ha.ne', sub_mul, sub_mul, div_mul_cancel₀ _ ha.ne', one_mul] at w
  linarith only [w, mul_le_mul_of_nonneg_right h ha.le]

end
end Theory.KitaevCut.LogRatio
