import OddsEnds

/-!
# The extreme mark fractions converge to physical couplings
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

theorem normalized_at (n : ℕ) (r : ℝ) :
    point n r = (2*r*(2+r)-6*r/((n:ℝ)+1))/((2+r)^2-(2+6*r)/((n:ℝ)+1)) := by
  have hn : ((n:ℝ)+1) ≠ 0 := by positivity
  rw [point,total,first,second,last]
  conv_lhs =>
    rw [← div_div_div_cancel_right₀ hn]
  congr 1 <;> field_simp <;> ring

theorem point_limit (hr : 0 < r) (hT : Tendsto T atTop (𝓝 r)) (hL : Tendsto L atTop atTop) :
    Tendsto (fun n => point (L n) (T n)) atTop (𝓝 (Zoom.rate r)) := by
  have hv := Fraction.volume.comp hL
  have h1 := hT.const_add 2
  have h2 := hT.const_mul 6
  have ha := ((hT.const_mul 2).mul h1).sub (h2.div_atTop hv)
  have hb := (h1.pow 2).sub ((h2.const_add 2).div_atTop hv)
  rw [sub_zero] at ha hb
  have hh := ha.div hb (by positivity)
  rw [show 2*r*(2+r)/(2+r)^2 = Zoom.rate r by unfold Zoom.rate;field_simp] at hh
  simp_rw [normalized_at]
  exact hh

theorem positions :
    0 < rootLimit ∧ rootLimit ≤ lastLimit ∧ lastLimit < 1 ∧
      9/100 < Zoom.rate rootLimit ∧ Zoom.rate lastLimit < 4/25 := by
  have h := (lastRoot_greatest 0).1
  exact ⟨by linarith only [Theory.KitaevCut.Count.Interval98.limit_lower],
    rootLimit_le_lastLimit,(lastLimit_lt 0).trans_le (root_bounds h.1 h.2).2,
    by linarith only [Zoom.numeric_lower],
    by linarith only [Zoom.numeric_upper first_zero_from_roots]⟩

theorem between_rates : Zoom.rate rootLimit ≤ Zoom.rate lastLimit := by
  rcases rootLimit_le_lastLimit.eq_or_lt with e|e
  · rw [e]
  exact (Zoom.rate_mono rootLimit_mem.1 e).le

end
end Theory.KitaevCut.Odds
