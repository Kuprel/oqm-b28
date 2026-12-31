import PairDecayFourier

/-!
# An integrable envelope at scale one over the square root
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.PairDecay
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open scoped Real
open Polynomial MeasureTheory

variable {x M : ℝ}

def kernel (c : ℝ) (k : ℕ) (x : ℝ) := (1 + (Real.sqrt c * Real.sqrt k * x)^2)⁻¹

theorem continuous_kernel (c : ℝ) (k : ℕ) : Continuous (kernel c k) := by
  unfold kernel
  refine (show Continuous (fun x : ℝ => 1 + (Real.sqrt c*Real.sqrt k*x)^2) by
    fun_prop).inv₀ (fun x => ?_)
  exact ne_of_gt (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _))

theorem integral_kernel (hc : 0 < c) (hk : 0 < k) (a b : ℝ) :
    (∫ x : ℝ in a..b, kernel c k x) ≤ π / (Real.sqrt c * Real.sqrt k) := by
  let w := Real.sqrt c * Real.sqrt k
  have hw : 0 < w := by unfold w; positivity
  have he := intervalIntegral.integral_comp_mul_left (a:=a) (b:=b)
    (fun y : ℝ => (1+y^2)⁻¹) hw.ne'
  change (∫ x : ℝ in a..b, (1+(w*x)^2)⁻¹) ≤ π/w
  rw [he,smul_eq_mul,integral_inv_one_add_sq,div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hw).le
  linarith only [Real.arctan_lt_pi_div_two (w*b),Real.neg_pi_div_two_lt_arctan (w*a)]

theorem scalar_majorant (hz : 0 ≤ z) (k : ℕ) :
    (1 + (k:ℝ)*z) ≤ (1+z)^k := one_add_mul_le_pow (by linarith) k

theorem scalar_decay (hz : 0 ≤ z) (hz' : 0 ≤ 1-z) (k : ℕ) :
    (1-z)^k ≤ (1 + (k:ℝ)*z)⁻¹ := by
  have hh : 1-z ≤ (1+z)⁻¹ := by
    rw [← one_div,le_div_iff₀ (by positivity)]
    nlinarith only [sq_nonneg z]
  apply (pow_le_pow_left₀ hz' hh k).trans
  rw [inv_pow]
  rw [← one_div,← one_div]
  exact one_div_le_one_div_of_le (by positivity) (scalar_majorant hz k)

theorem kernel_eq (hc : 0 ≤ c) (k : ℕ) (x : ℝ) :
    kernel c k x = (1 + (k:ℝ)*(c*x^2))⁻¹ := by
  unfold kernel
  rw [mul_pow,mul_pow,Real.sq_sqrt hc,Real.sq_sqrt (by positivity)]
  ring

theorem power_kernel (hc : 0 < c) (h : 1/2 ≤ 1-c*x^2) (k : ℕ) :
    (1-c*x^2)^k ≤ kernel c k x := by
  rw [kernel_eq hc.le]
  exact scalar_decay (by positivity) (by linarith) k

end
end Theory.KitaevCut.PairDecay
