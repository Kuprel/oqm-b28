import SaddleCorrect

/-!
# Bounds for removal of the linear phase and the quadratic factor
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Saddle
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding PairDecay
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open scoped Real

def center (x a : ℂ) (k : ℕ) := Complex.exp (-(a*x*(step k:ℂ)))

theorem centered_norm {x a : ℂ} (ha : (a*x).re = 0) (k : ℕ) :
    ‖center x a k‖ = 1 := by
  rw [center,Complex.norm_exp,Complex.neg_re,Complex.mul_re,ha]
  simp

theorem scale_real (hk : 0 < k) : (k:ℝ)*(step k)^2 = 1 := by
  unfold step
  rw [inv_pow,Real.sq_sqrt (by positivity),mul_inv_cancel₀ (by positivity)]

theorem centered (x a d : ℂ) (k : ℕ) :
    center x a k = Complex.exp (d*(step k:ℂ)^2) * (factor x a d k)⁻¹ := by
  rw [center,factor,← Complex.exp_neg,← Complex.exp_add]
  unfold argument
  congr 1
  ring

theorem center_power {l : ℕ} (hk : 0 < k) (hl : l ≤ k) (x a d : ℂ) :
    center x a k ^ (k-l) =
      Complex.exp (d - (l:ℂ)*d*(step k:ℂ)^2) * ((factor x a d k)⁻¹)^(k-l) := by
  rw [centered x a d,mul_pow,← Complex.exp_natCast_mul,Nat.cast_sub hl]
  congr 2
  linear_combination d * scaled_sq hk

theorem inverse_bound {x a : ℂ} (ha : (a*x).re = 0) (d : ℂ) (hk : 0 < k)
    (hj : j ≤ k) :
    ‖((factor x a d k)⁻¹)^j‖ ≤ Real.exp |d.re| := by
  have hz : (factor x a d k)⁻¹ = center x a k * Complex.exp (-(d*(step k:ℂ)^2)) := by
    rw [centered x a d,Complex.exp_neg,mul_right_comm, mul_inv_cancel₀ (Complex.exp_ne_zero _),one_mul]
  have hm : (j:ℝ) * (step k)^2 ≤ 1 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (sq_nonneg _)).trans_eq (scale_real hk)
  rw [hz,mul_pow,norm_mul,norm_pow,centered_norm ha,one_pow,one_mul,← Complex.exp_natCast_mul,
    Complex.norm_exp,Real.exp_le_exp,← Complex.ofReal_natCast,← Complex.ofReal_pow,
    Complex.re_ofReal_mul,Complex.neg_re,Complex.re_mul_ofReal]
  calc
    _ = -d.re * ((j:ℝ)*(step k)^2) := by ring
    _ ≤ |d.re| * 1 := mul_le_mul (neg_le_abs _) hm (by positivity) (abs_nonneg _)
    _ = _ := mul_one _

theorem recenter_limit {L : ℕ → ℕ} (hl : Tendsto L atTop atTop) (d : ℂ) (l : ℕ) :
    Tendsto (fun k => Complex.exp (d-(l:ℂ)*d*(step (L k):ℂ)^2)) atTop
      (𝓝 (Complex.exp d)) := by
  simpa using ((((step_limit hl).pow 2).const_mul ((l:ℂ)*d)).const_sub d).cexp

theorem inv_factor_limit {L : ℕ → ℕ} (hl : Tendsto L atTop atTop)
    {a : ℕ → ℂ} {p : ℂ} (ha : Tendsto a atTop (𝓝 p)) (x d : ℂ) :
    Tendsto (fun k => (factor x (a k) d (L k))⁻¹) atTop (𝓝 1) := by
  have he := (argument_limit hl ha x d).cexp
  rw [Complex.exp_zero] at he
  simpa [factor] using he.inv₀ one_ne_zero

end
end Theory.KitaevCut.Saddle
