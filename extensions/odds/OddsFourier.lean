import OddsBound

/-!
# Fourier extraction for a single starting configuration
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Odds
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding PairDecay Saddle Band Moving
open scoped Real
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y w d M θ : ℝ} {l : ℕ}
variable {T : ℕ → ℝ} {L : ℕ → ℕ}

open MeasureTheory
variable {u : Cube n}

def sample (u : Cube n) (k i : ℕ) (t θ : ℝ) :=
  (growth n t:ℂ)⁻¹^k * (val t θ (half n k u) * PairDecay.ray (-θ)^i)

def wide (u : Cube n) (k i : ℕ) (t : ℝ) :=
  (Band.window k).indicator (fun y => sample u k i t (angle y k))

def factor (n k i : ℕ) (t : ℝ) := √(k:ℝ)*(growth n t)⁻¹^k*t^i*(2*π)
def number (u : Cube n) (k i : ℕ) := (half n k u).coeff i

theorem measurable (u : Cube n) (k i : ℕ) (t : ℝ) :
    AEStronglyMeasurable (wide u k i t) volume := by
  have h : Continuous (fun y => angle y k) := continuous_id.mul continuous_const
  have hc : Continuous (sample u k i t) := continuous_const.mul (continuous_value _ _ _)
  exact (hc.comp h).aestronglyMeasurable.indicator measurableSet_Ioc

theorem integral (hk : 0 < k) (u : Cube n) (i : ℕ) (t : ℝ) :
    (∫ y : ℝ, wide u k i t y) = ((factor n k i t*(number u k i:ℝ):ℝ):ℂ) := by
  unfold wide Band.window angle
  rw [integral_indicator measurableSet_Ioc,← intervalIntegral.integral_of_le
    (neg_le_self (extent_nonneg k)),
    intervalIntegral.integral_comp_mul_right _ (step_pos hk).ne',neg_mul,edge hk,
    Complex.real_smul,Saddle.step,inv_inv]
  unfold sample factor number
  rw [intervalIntegral.integral_const_mul,integral_value]
  push_cast
  ring

theorem envelope (hn : 0 < n) (ht : 0 < p) :
    ∃ f : ℝ → ℝ, Integrable f volume ∧ ∀ᶠ t in 𝓝 p, ∀ u : Cube n, ∀ k i : ℕ, ∀ y : ℝ,
      ‖wide u k i t y‖ ≤ f y := by
  obtain ⟨c,R,B,hc,hR,_,h⟩ := handles_near hn ht
  refine ⟨roof c R 0,roof_integrable hc R 0,?_⟩
  filter_upwards [h,Ioi_mem_nhds ht] with t h hp u k i y
  unfold wide
  by_cases hy : y ∈ Band.window k
  · have hk : 0 < k := by
      by_contra! h
      obtain rfl := Nat.eq_zero_of_le_zero h
      simp [Band.window,extent] at hy
    obtain ⟨h1,_,hd,_⟩ := h k _ (angle_le hk hy)
    rw [Set.indicator_of_mem hy,roof,← kernel_scale hc hk,abs_zero,zero_mul,add_zero,
      sample,← mul_assoc,norm_mul,norm_pow,ray_norm,one_pow,mul_one]
    have he := hd u
    refine he.trans ?_
    have hr : 0 ≤ 1-c*angle y k^2 := by linarith only [h1]
    refine (mul_le_of_le_one_right (by positivity) (moderate hp _)).trans ?_
    exact mul_le_mul_of_nonneg_left (power_kernel hc h1 k) hR.le
  rw [Set.indicator_of_notMem hy,norm_zero,roof]
  positivity

end
end Theory.KitaevCut.Odds
