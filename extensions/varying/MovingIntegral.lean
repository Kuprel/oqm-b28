import MovingEnvelope

/-!
# Dominated convergence with moving lengths and radii
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Moving
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding PairDecay Saddle Band
open scoped Real
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y w d M θ : ℝ} {l : ℕ}
variable {T : ℕ → ℝ} {L : ℕ → ℕ}

open MeasureTheory
variable {I : ℕ → ℕ} {g : ℝ}

theorem rounding (hL : Tendsto L atTop atTop) (h : ∀ᶠ k in atTop, |Band.offset n (T k) (L k) (I k)| ≤ 1) (y : ℝ) :
    Tendsto (fun k => Band.offset n (T k) (L k) (I k) * angle y (L k)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hh := tendsto_zero_iff_norm_tendsto_zero.mp ((angle_cont y).comp hL)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [h] with k hk
  rw [norm_mul,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) hk

theorem wide_along (hL : Tendsto L atTop atTop) (h : ∀ᶠ k in atTop, |Band.offset n (T k) (L k) (I k)| ≤ 1)
    (hf : Tendsto (fun k => centeredVal n (L k) d (T k) (angle y (L k))) atTop (𝓝 (g:ℂ))) :
    Tendsto (fun k => wide n (L k) (I k) d (T k) y) atTop (𝓝 (g:ℂ)) := by
  have hc : Continuous PairDecay.ray := by unfold PairDecay.ray;fun_prop
  have hg := (hc.tendsto _).comp (rounding hL h y)
  rw [show PairDecay.ray 0 = 1 by simp [PairDecay.ray]] at hg
  have hh := hf.mul hg
  rw [mul_one] at hh
  refine hh.congr' ?_
  filter_upwards [hL.eventually (window_large y)] with k hk
  rw [wide,Set.indicator_of_mem hk,phase_identity]
  rfl

theorem integrated {v : ℝ} (hn : 0 < n) (ht : 0 < t) (hT : Tendsto T atTop (𝓝 t))
    (hL : Tendsto L atTop atTop)
    (h : ∀ y, Tendsto (fun k => wide n (L k) (I k) d (T k) y) atTop (𝓝 (Band.weight n t v y:ℂ))) :
    Integrable (Band.weight n t v) volume ∧
    Tendsto (fun k : ℕ => √(L k) * Band.coefficient n (L k) (I k) d (T k)) atTop
      (𝓝 (∫ y : ℝ, Band.weight n t v y)) := by
  obtain ⟨f,hf,hbound⟩ := wide_near hn ht d
  constructor
  · refine hf.mono' (weight_cont n t v).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [← Complex.norm_real]
    exact le_of_tendsto (h y).norm ((hT.eventually hbound).mono fun _ hh => hh _ _ _)
  have hh : Tendsto (fun k => ∫ y : ℝ, wide n (L k) (I k) d (T k) y) atTop
      (𝓝 (∫ y : ℝ, (Band.weight n t v y:ℂ))) :=
    tendsto_integral_filter_of_dominated_convergence f
      (Eventually.of_forall fun _ => wide_measurable _ _ _ _ _)
      ((hT.eventually hbound).mono fun _ hh => Eventually.of_forall fun _ => hh _ _ _) hf (Eventually.of_forall h)
  have he : (∫ y : ℝ, (Band.weight n t v y:ℂ)) = Complex.ofReal (∫ y : ℝ, Band.weight n t v y) :=
    integral_ofReal (μ:=volume) (𝕜:=ℂ) (f:=Band.weight n t v)
  rw [he] at hh
  have hr := (Complex.continuous_re.tendsto _).comp hh
  rw [Complex.ofReal_re] at hr
  refine hr.congr' ?_
  filter_upwards [hL.eventually (eventually_gt_atTop 0)] with k hk
  rw [Function.comp_apply,wide_integral hk,Complex.ofReal_re]

end
end Theory.KitaevCut.Moving
