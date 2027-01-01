import MovingCorrect

/-!
# Centered powers for a sequence of radii and lengths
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

theorem centered (hn : 0 < n) (ht : 0 < t) (hT : Tendsto T atTop (𝓝 t))
    (hL : Tendsto L atTop atTop) (y : ℝ) (l : ℕ) :
    Tendsto (fun k => frequency n (T k) (angle y (L k))^(L k-l))
      atTop (𝓝 ((gauss n t y:ℂ) • base n t)) := by
  have hj := (hT.eventually (Ioi_mem_nhds ht)).mono (fun _ h => correction h n)
  have hh : Tendsto (fun j : ℕ => castC (PairDecay.plain n t) ^ j) atTop (𝓝 (base n t)) := by
    simpa only [phase_base] using base_limit ht n
  obtain ⟨M,hM⟩ := powers_near hn ht
  have hb : ∀ᶠ k : ℕ in atTop, ∀ j : ℕ,
      ‖(castC (PairDecay.plain n (T k)) + jump (imag y) (L k) • castC (ink n (T k)))^j‖ ≤ M := by
    filter_upwards [hT.eventually hM] with k hk j
    simpa only [phase_eq] using hk (angle y (L k)) j
  have ha := (Complex.continuous_ofReal.tendsto _).comp ((density_cont hn ht).tendsto.comp hT)
  have hd := (Complex.continuous_ofReal.tendsto _).comp ((curvature_cont hn ht).tendsto.comp hT)
  have hP := (castC_continuous.tendsto _).comp ((plain_cont hn ht).tendsto.comp hT)
  have hA := (castC_continuous.tendsto _).comp ((ink_cont hn ht).tendsto.comp hT)
  have hX := (castC_continuous.tendsto _).comp ((proj_cont hn ht).tendsto.comp hT)
  have hY := (castC_continuous.tendsto _).comp ((slope_cont hn ht).tendsto.comp hT)
  have hZ := (castC_continuous.tendsto _).comp ((quad_cont hn ht).tendsto.comp hT)
  simp_rw [frequency,turn_eq,phase_eq,gauss_eq]
  exact Saddle.limit hL l ha hd (fun _ => by simp [imag]) hP hA hX hY hZ hj hh hb

theorem ray_cont : Continuous PairDecay.ray := by unfold PairDecay.ray; fun_prop

theorem turns (hn : 0 < n) (ht : 0 < t) (hT : Tendsto T atTop (𝓝 t))
    (hL : Tendsto L atTop atTop) (y : ℝ) :
    Tendsto (fun k => turn n (T k) (angle y (L k))) atTop (𝓝 (turn n t 0)) := by
  have ha := (density_cont hn ht).tendsto.comp hT
  have hy := (angle_cont y).comp hL
  exact (ray_cont.tendsto _).comp (ha.mul hy).neg

theorem frequency_limit (hn : 0 < n) (ht : 0 < t) (hT : Tendsto T atTop (𝓝 t))
    (hL : Tendsto L atTop atTop) (y : ℝ) :
    Tendsto (fun k => frequency n (T k) (angle y (L k))) atTop (𝓝 (frequency n t 0)) := by
  have hP := (castC_continuous.tendsto _).comp ((plain_cont hn ht).tendsto.comp hT)
  have hA := (castC_continuous.tendsto _).comp ((ink_cont hn ht).tendsto.comp hT)
  have hh := hP.add ((jump_limit hL (imag y)).smul hA)
  rw [zero_smul,add_zero] at hh
  simp_rw [frequency,phase_eq,phase_base]
  exact (turns hn ht hT hL y).smul hh

theorem enter_limit (hn : 0 < n) (ht : 0 < t) (hT : Tendsto T atTop (𝓝 t))
    (hL : Tendsto L atTop atTop) (y : ℝ) :
    Tendsto (fun k => enter n (T k) (angle y (L k))) atTop (𝓝 (enter n t 0)) := by
  have hg := ((growth_cont hn ht).tendsto.comp hT).inv₀ (growth_pos ht n).ne'
  have hr := (ray_cont.tendsto _).comp ((angle_cont y).comp hL)
  apply tendsto_pi_nhds.mpr; intro i
  apply tendsto_pi_nhds.mpr; intro j
  simp only [enter,Matrix.smul_apply,smul_eq_mul,select]
  apply (turns hn ht hT hL y).mul
  apply Tendsto.mul _ hr
  exact (Complex.continuous_ofReal.tendsto _).comp (hg.mul (hT.mul_const _))

end
end Theory.KitaevCut.Moving
