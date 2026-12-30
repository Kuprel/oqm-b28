import RenewalNewton
import Mathlib.Analysis.Complex.Hadamard

/-!
# Interpolation on two circles

A holomorphic vector on a closed annulus has a bound at intermediate
radii from the two circle bounds. The arithmetic mean of those bounds
is enough. The larger circle carries the smaller bound.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Newton
open Set Complex.HadamardThreeLines
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {a b r : ℝ}

def onStrip (a b : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((Real.log a : ℂ) + z * ((Real.log b : ℂ) - (Real.log a : ℂ)))

theorem norm_strip (a b : ℝ) (z : ℂ) :
    ‖onStrip a b z‖ = Real.exp (Real.log a + z.re * (Real.log b - Real.log a)) := by
  simp [onStrip, Complex.norm_exp]

theorem in_strip (ha : 0 < a) (hab : a < b) {z : ℂ}
    (hz : z ∈ verticalClosedStrip 0 1) : ‖onStrip a b z‖ ∈ Icc a b := by
  have hlo := Real.log_lt_log ha hab
  have h0 : 0 ≤ z.re := hz.1
  have h1 : z.re ≤ 1 := hz.2
  rw [norm_strip]
  constructor
  · nth_rw 1 [← Real.exp_log ha]
    apply Real.exp_le_exp.mpr
    nlinarith
  · calc
      _ ≤ Real.exp (Real.log b) := Real.exp_le_exp.mpr (by nlinarith)
      _ = b := Real.exp_log (ha.trans hab)

theorem three_lines (ha : 0 < a) (hab : a < b) (hr : r ∈ Icc a b)
    {f : ℂ → E} (hd : ∀ z, z ≠ 0 → DifferentiableAt ℂ f z)
    {L U : ℝ} (hU : U ≤ L) (hL : ∀ z : ℂ, ‖z‖ = a → ‖f z‖ ≤ L)
    (hR : ∀ z : ℂ, ‖z‖ = b → ‖f z‖ ≤ U) :
    ‖f (r : ℂ)‖ ≤ L - ((r-a)/(b-a)) * (L-U) := by
  let g := f ∘ onStrip a b
  have hg : Differentiable ℂ g := by
    intro z
    have h : DifferentiableAt ℂ (onStrip a b) z := by unfold onStrip; fun_prop
    exact (hd (onStrip a b z) (Complex.exp_ne_zero _)).comp z h
  have hb := ha.trans hab
  have hr0 := ha.trans_le hr.1
  have bd : BddAbove ((norm ∘ g) '' verticalClosedStrip 0 1) := by
    let K : Set ℂ := {z | ‖z‖ ∈ Icc a b}
    have hc : IsCompact K := by
      apply IsCompact.of_isClosed_subset (isCompact_closedBall (0:ℂ) b)
      · exact isClosed_Icc.preimage continuous_norm
      · intro z hz
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hz.2
    have hfc : ContinuousOn (norm ∘ f) K := by
      intro z hz
      have hz0 := norm_pos_iff.mp (ha.trans_le hz.1)
      exact (hd z hz0).continuousAt.norm.continuousWithinAt
    apply (hc.bddAbove_image hfc).mono
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨onStrip a b z, in_strip ha hab hz, rfl⟩
  let t := (Real.log r - Real.log a)/(Real.log b - Real.log a)
  have hba := sub_pos.mpr (Real.log_lt_log ha hab)
  have ht : t * (Real.log b - Real.log a) = Real.log r - Real.log a :=
    div_mul_cancel₀ _ hba.ne'
  have h0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr (Real.log_le_log ha hr.1)) hba.le
  have h1 : t ≤ 1 := (div_le_one hba).mpr (by linarith [Real.log_le_log hr0 hr.2])
  have ht' : (t:ℂ) ∈ verticalClosedStrip 0 1 := ⟨h0,h1⟩
  have ht0 : onStrip a b t = (r:ℂ) := by
    unfold onStrip
    rw [← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_exp,
      ht, add_sub_cancel, Real.exp_log hr0]
  have left (z : ℂ) (hz : z ∈ Complex.re ⁻¹' {0}) : ‖g z‖ ≤ L := by
    apply hL
    change z.re = 0 at hz
    rw [norm_strip, hz, show (0:ℝ)*(Real.log b-Real.log a) = 0 by simp, add_zero, Real.exp_log ha]
  have right (z : ℂ) (hz : z ∈ Complex.re ⁻¹' {1}) : ‖g z‖ ≤ U := by
    apply hR
    change z.re = 1 at hz
    rw [norm_strip, hz, one_mul, add_sub_cancel, Real.exp_log hb]
  have hu0 : 0 ≤ U := (norm_nonneg _).trans (hR b (by simp [hb.le]))
  have h := norm_le_interp_of_mem_verticalClosedStrip₀₁' g ht'
    hg.diffContOnCl bd left right
  rw [show g (t:ℂ) = f r by simp [g, ht0], Complex.ofReal_re] at h
  apply h.trans
  apply (Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr h1) h0
    (hu0.trans hU) hu0 (by ring)).trans
  have hcv := convexOn_exp.2 (Set.mem_univ (Real.log a)) (Set.mem_univ (Real.log b))
    (sub_nonneg.mpr h1) h0 (by ring)
  simp only [smul_eq_mul, Real.exp_log ha, Real.exp_log hb] at hcv
  rw [show (1-t)*Real.log a + t*Real.log b = Real.log r by linarith, Real.exp_log hr0] at hcv
  have htr : (r-a)/(b-a) ≤ t := (div_le_iff₀ (sub_pos.mpr hab)).mpr (by linarith)
  linarith [mul_le_mul_of_nonneg_right htr (sub_nonneg.mpr hU)]

end
end Theory.KitaevCut.Renewal.Newton
