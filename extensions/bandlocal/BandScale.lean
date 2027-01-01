import BandIntegral

/-!
# Rescaling the integration interval to the central limit scale
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Band
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding PairDecay Saddle
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open scoped Real
open Polynomial MeasureTheory
variable {x y w d g M θ : ℝ} {l : ℕ}

theorem extent_nonneg (k : ℕ) : 0 ≤ extent k := by unfold extent;positivity

theorem step_pos (hk : 0 < k) : 0 < Saddle.step k := by unfold Saddle.step;positivity

theorem edge (hk : 0 < k) : extent k * Saddle.step k = π := by
  rw [extent,Saddle.step,mul_assoc,mul_inv_cancel₀ (by positivity),mul_one]

theorem angle_le (hk : 0 < k) (hy : y ∈ window k) : |angle y k| ≤ π := by
  have hh : |y| ≤ extent k := abs_le.mpr ⟨hy.1.le,hy.2⟩
  rw [angle,abs_mul,abs_of_pos (step_pos hk)]
  exact (mul_le_mul_of_nonneg_right hh (step_pos hk).le).trans_eq (edge hk)

theorem window_large (y : ℝ) : ∀ᶠ k in atTop, y ∈ window k := by
  have h : Tendsto (fun k => |angle y k|) atTop (𝓝 0) := by
    simpa using (angle_cont y).abs
  filter_upwards [eventually_gt_atTop 0,h.eventually (gt_mem_nhds Real.pi_pos)] with k hk hl
  rw [angle,abs_mul,abs_of_pos (step_pos hk),← edge hk] at hl
  have hh := abs_lt.mp (lt_of_mul_lt_mul_right hl (step_pos hk).le)
  exact ⟨hh.1,hh.2.le⟩

theorem wide_integral (hk : 0 < k) (n i : ℕ) (d t : ℝ) :
    (∫ y : ℝ, wide n k i d t y) = ((√k * coefficient n k i d t:ℝ):ℂ) := by
  unfold wide window angle
  rw [integral_indicator measurableSet_Ioc,← intervalIntegral.integral_of_le
    (neg_le_self (extent_nonneg k)),
    intervalIntegral.integral_comp_mul_right _ (step_pos hk).ne',neg_mul,edge hk,
    sample_integral,Complex.real_smul,Saddle.step,inv_inv,Complex.ofReal_mul]

end
end Theory.KitaevCut.Band
