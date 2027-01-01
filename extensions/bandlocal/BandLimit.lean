import BandEnvelope
import BandIndex

/-!
# A positive local limit for signed coefficients at the mean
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

def weight (n : ℕ) (t v y : ℝ) := gauss n t y ^ 2 * v

theorem weight_cont (n : ℕ) (t v : ℝ) : Continuous (weight n t v) := by
  unfold weight gauss
  fun_prop

theorem weight_int {v : ℝ} (hn : 0 < n) (ht : 0 < t)
    (h : ∀ y, Tendsto (fun k => wide n k (I k) d t y) atTop (𝓝 (weight n t v y:ℂ))) :
    Integrable (weight n t v) volume ∧
    Tendsto (fun k : ℕ => √k * coefficient n k (I k) d t) atTop
      (𝓝 (∫ y : ℝ, weight n t v y)) := by
  obtain ⟨f,hf,hbound⟩ := wide_bound hn ht d
  constructor
  · refine hf.mono' (weight_cont n t v).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [← Complex.norm_real]
    exact le_of_tendsto (h y).norm (Eventually.of_forall fun k => hbound _ _ _)
  have hh : Tendsto (fun k => ∫ y : ℝ, wide n k (I k) d t y) atTop
      (𝓝 (∫ y : ℝ, (weight n t v y:ℂ))) :=
    tendsto_integral_of_dominated_convergence f (fun k => wide_measurable _ _ _ _ _) hf
      (fun _ => Eventually.of_forall fun _ => hbound _ _ _) (Eventually.of_forall h)
  have he : (∫ y : ℝ, (weight n t v y:ℂ)) = Complex.ofReal (∫ y : ℝ, weight n t v y) :=
    integral_ofReal (μ:=volume) (𝕜:=ℂ) (f:=weight n t v)
  rw [he] at hh
  have hr := (Complex.continuous_re.tendsto _).comp hh
  rw [Complex.ofReal_re] at hr
  refine hr.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [Function.comp_apply,wide_integral hk,Complex.ofReal_re]

theorem total_pos {v : ℝ} (hv : 0 < v) (hi : Integrable (weight n t v) volume) :
    0 < ∫ y : ℝ, weight n t v y := by
  have hp (y : ℝ) : 0 < weight n t v y := mul_pos (sq_pos_of_pos (gauss_pos n t y)) hv
  have h : Function.support (weight n t v) = Set.univ :=
    Set.eq_univ_of_forall fun y => (hp y).ne'
  rw [integral_pos_iff_support_of_nonneg (fun y => (hp y).le) hi,h,Real.volume_univ]
  exact ENNReal.zero_lt_top

theorem positive_local (hn : 0 < n) (ht : 0 < t)
    (he : ∀ᶠ k in atTop, d + 1 < excess n k t)
    (hI : ∀ᶠ k in atTop, |offset n t k (I k)| ≤ 1) :
    ∃ v : ℝ, 0 < v ∧ Tendsto (fun k : ℕ => √k * coefficient n k (I k) d t) atTop (𝓝 v) := by
  obtain ⟨v,hv,h⟩ := positive_limit hn ht he
  have hl (y : ℝ) : Tendsto (fun k => wide n k (I k) d t y) atTop (𝓝 (weight n t v y:ℂ)) :=
    wide_limit hI (h y)
  obtain ⟨hi,ht'⟩ := weight_int hn ht hl
  exact ⟨_,total_pos hv hi,ht'⟩

end
end Theory.KitaevCut.Band
