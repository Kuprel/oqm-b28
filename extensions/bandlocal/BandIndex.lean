import BandScale

/-!
# Centering at an integer index by a bounded change of phase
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

variable {I : ℕ → ℕ}

def offset (n : ℕ) (t : ℝ) (k i : ℕ) : ℝ := 2*(k:ℝ)*density n t - i

theorem phase_identity (n k i : ℕ) (d t θ : ℝ) :
    sample n k i d t θ = centeredVal n k d t θ * PairDecay.ray (offset n t k i * θ) := by
  have h : turn n t θ ^ (2*k) * PairDecay.ray (offset n t k i * θ) = PairDecay.ray (-θ)^i := by
    simp only [turn,PairDecay.ray,← Complex.exp_natCast_mul,← Complex.exp_add,offset]
    push_cast
    congr 1
    ring
  rw [sample,centeredVal,← h]
  ring

theorem offset_vanish (h : ∀ᶠ k in atTop, |offset n t k (I k)| ≤ 1) (y : ℝ) :
    Tendsto (fun k => offset n t k (I k) * angle y k) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hh := tendsto_zero_iff_norm_tendsto_zero.mp (angle_cont y)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [h] with k hk
  rw [norm_mul,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) hk

theorem wide_limit (h : ∀ᶠ k in atTop, |offset n t k (I k)| ≤ 1)
    (hf : Tendsto (fun k => centeredVal n k d t (angle y k)) atTop (𝓝 (g:ℂ))) :
    Tendsto (fun k => wide n k (I k) d t y) atTop (𝓝 (g:ℂ)) := by
  have hc : Continuous PairDecay.ray := by unfold PairDecay.ray;fun_prop
  have hg := (hc.tendsto _).comp (offset_vanish h y)
  rw [show PairDecay.ray 0 = 1 by simp [PairDecay.ray]] at hg
  have hh := hf.mul hg
  rw [mul_one] at hh
  refine hh.congr' ?_
  filter_upwards [window_large y] with k hk
  rw [wide,Set.indicator_of_mem hk,phase_identity]
  rfl

end
end Theory.KitaevCut.Band
