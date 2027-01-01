import OddsPhase

/-!
# The same positive prefactor for all starting states and fixed shifts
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
variable {I : ℕ → ℕ}

theorem pointwise_cont (n : ℕ) (t : ℝ) (u : Cube n) :
    Continuous (fun y => integrand n t y * mode n t u) := by
  unfold integrand gauss
  fun_prop

theorem scaled (hn : 0 < n) (ht : 0 < t) (hT : Tendsto T atTop (𝓝 t))
    (hL : Tendsto L atTop atTop)
    (hi : ∀ᶠ k in atTop, (L k:ℝ)*density n (T k) = (I k:ℝ))
    (u : Cube n) (j : ℕ) :
    Integrable (fun y => integrand n t y * mode n t u) volume ∧
    Tendsto (fun k => factor n (L k) (I k+j) (T k) *
      (number u (L k) (I k+j):ℝ)) atTop
      (𝓝 ((∫ y : ℝ, integrand n t y)*mode n t u)) := by
  obtain ⟨f,hf,hbound⟩ := envelope hn ht
  have h := along hn ht hT hL hi u j
  constructor
  · refine hf.mono' (pointwise_cont n t u).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [← Complex.norm_real]
    exact le_of_tendsto (h y).norm ((hT.eventually hbound).mono fun _ hh => hh _ _ _ _)
  have hh : Tendsto (fun k => ∫ y : ℝ, wide u (L k) (I k+j) (T k) y) atTop
      (𝓝 (∫ y : ℝ, ((integrand n t y * mode n t u:ℝ):ℂ))) :=
    tendsto_integral_filter_of_dominated_convergence f
      (Eventually.of_forall fun _ => measurable _ _ _ _)
      ((hT.eventually hbound).mono fun _ hh => Eventually.of_forall fun _ => hh _ _ _ _) hf (Eventually.of_forall h)
  have he : (∫ y : ℝ, ((integrand n t y * mode n t u:ℝ):ℂ)) =
      Complex.ofReal (∫ y : ℝ, integrand n t y * mode n t u) :=
    integral_ofReal (μ:=volume) (𝕜:=ℂ) (f:=fun y => integrand n t y * mode n t u)
  rw [he,integral_mul_const] at hh
  have hr := (Complex.continuous_re.tendsto _).comp hh
  rw [Complex.ofReal_re] at hr
  refine hr.congr' ?_
  filter_upwards [hL.eventually (eventually_gt_atTop 0)] with k hk
  rw [Function.comp_apply,integral hk,Complex.ofReal_re]

theorem scale_positive (ht : 0 < t) (u : Cube n)
    (hi : Integrable (fun y => integrand n t y * mode n t u) volume) :
    0 < ∫ y : ℝ, integrand n t y := by
  have hs : 0 < sumMode n t := by
    unfold sumMode dotProduct
    apply Finset.sum_pos
    · intro i _
      simpa only [Pi.one_apply,mul_one] using mode_pos ht n i
    exact univ_nonempty
  have hp (y : ℝ) : 0 < integrand n t y * mode n t u :=
    mul_pos (mul_pos (gauss_pos n t y) hs) (mode_pos ht n u)
  have h : Function.support (fun y => integrand n t y * mode n t u) = Set.univ :=
    Set.eq_univ_of_forall fun y => (hp y).ne'
  have he : 0 < ∫ y : ℝ, integrand n t y * mode n t u := by
    rw [integral_pos_iff_support_of_nonneg (fun y => (hp y).le) hi,h,Real.volume_univ]
    exact ENNReal.zero_lt_top
  rw [integral_mul_const] at he
  exact pos_of_mul_pos_left he (mode_pos ht n u).le

end
end Theory.KitaevCut.Odds
