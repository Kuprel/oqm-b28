import BandDense

/-!
# Growth per site and the effect of the missing pin
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Fraction
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding PairDecay Saddle Band
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open scoped Real

def rate (n : ℕ) (t : ℝ) := growth n t / ((n:ℝ)+1)
def pressure (t : ℝ) := (2+t)^2 - Descent.limit t

theorem pin_bounds (ht : 0 < t) (n : ℕ) :
    t * Splice.signal t n - 1 ≤ |signed n t| ∧ |signed n t| ≤ t * Splice.signal t n + 1 := by
  obtain ⟨v,hv⟩ := witness n ht
  obtain ⟨u,s,hu⟩ := Splice.exists_arm ht n
  rw [← Splice.signed_signal ht hu]
  refine ⟨?_,near_root ht hv hu⟩
  have hn := hu.least v
  rw [hv.unit,mul_one] at hn
  have h := abs_le_of_sq_le_sq (hn.trans (upper_square hv)) (by positivity)
  exact sub_le_iff_le_add.mpr ((le_abs_self s).trans h)

theorem volume : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
  tendsto_atTop_mono (fun n : ℕ => show (n:ℝ) ≤ n+1 by linarith) tendsto_natCast_atTop_atTop

theorem cost_limit (ht : 0 < t) :
    Tendsto (fun n : ℕ => (signed n t)^2 / ((n:ℝ)+1)) atTop (𝓝 (Descent.limit t)) := by
  have h := (Splice.signal_limit ht).const_mul t
  have hz := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop (Real.tendsto_sqrt_atTop.comp volume)
  have hl := h.sub hz
  have hu := h.add hz
  rw [sub_zero] at hl
  rw [add_zero] at hu
  have he : Tendsto (fun n : ℕ => |signed n t| / √((n:ℝ)+1)) atTop
      (𝓝 (t * (√(2*bulk t)/(t/(2+t))))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu ?_ ?_ <;> intro n
    · change t * (Splice.signal t n / √((n:ℝ)+1)) - 1 / √((n:ℝ)+1) ≤ _
      rw [← mul_div_assoc,← sub_div]
      exact div_le_div_of_nonneg_right (pin_bounds ht n).1 (by positivity)
    · change _ ≤ t * (Splice.signal t n / √((n:ℝ)+1)) + 1 / √((n:ℝ)+1)
      rw [← mul_div_assoc,← add_div]
      exact div_le_div_of_nonneg_right (pin_bounds ht n).2 (by positivity)
  refine (he.pow 2).congr' (Eventually.of_forall fun n => ?_)
  rw [div_pow,sq_abs,Real.sq_sqrt (by positivity)]

theorem rate_limit (ht : 0 < t) :
    Tendsto (fun n => rate n t) atTop (𝓝 (pressure t)) := by
  have h := (tendsto_const_nhds (x:=1+(t-1)^2-(2+t)^2)).div_atTop volume
  have hh := (tendsto_const_nhds (x:=(2+t)^2)).add h
  rw [add_zero] at hh
  refine (hh.sub (cost_limit ht)).congr' (Eventually.of_forall fun n => ?_)
  simp only [rate,growth,lead,radius,Zoom.scalar]
  field_simp
  ring

theorem lower (ht : 0 < t) : 4 + 4*t ≤ pressure t := by
  have hu : Descent.limit t ≤ t^2 := le_of_tendsto (Descent.level_limit ht)
    (Eventually.of_forall (Descent.level_bound ht))
  rw [pressure]
  linarith only [hu]

theorem upper (t : ℝ) : pressure t ≤ (2+t)^2 :=
  sub_le_self _ (sq_nonneg _)

theorem positive (ht : 0 < t) : 0 < pressure t :=
  lt_of_lt_of_le (by positivity) (lower ht)

end
end Theory.KitaevCut.Fraction
