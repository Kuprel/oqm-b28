import TrialSound
import Kitaev.Modulus

/-! Upper bounds between the trial points. -/
set_option autoImplicit false
namespace Theory.KitaevCut.Trial.Envelope
open KitaevLimit Set
open scoped Real

variable {x L b s q t : ℝ}

/-- If x is to the right of L and its rescaled density reaches q,
a bound at b forces x past the next endpoint. -/
theorem advance (hx : x ∈ Icc 0 (1/2 : ℝ)) (large : q ≤ √(2*densityE x)) (prev : L ≤ x)
    (hb : b ∈ Icc 0 (1/2 : ℝ)) (hs : 0 ≤ s) (hs' : s < 1)
    (v : densityE b ≤ t) (h : 2*t ≤ s^2) (overlap : b*(1-q) < L*(1-s)) :
    b*(1+q)/(1+s) ≤ x := by
  have small : √(2*densityE b) ≤ s := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨hs, by linarith only [h, v]⟩
  have key : b*q ≤ x*s + |b-x| := by
    linarith only [(abs_le.mp (density_sqrt_compare hx hb)).2,
      mul_le_mul_of_nonneg_left small hx.1, mul_le_mul_of_nonneg_left large hb.1]
  rcases le_total x b with a|a
  · rw [abs_of_nonneg (sub_nonneg.mpr a)] at key
    linarith only [key, overlap, mul_le_mul_of_nonneg_right prev (sub_nonneg.mpr hs'.le)]
  rw [abs_of_nonpos (sub_nonpos.mpr a), neg_sub] at key
  exact (div_le_iff₀ (by linarith only [hs] : 0 < 1+s)).mpr (by linarith only [key])

/-- The left edge of a possible excursion is controlled by the preceding zero. -/
theorem start {p : ℝ} (hp : 0.4601 ≤ p) (hz : densityE p = 0) (hx : x ∈ Icc p (1/2 : ℝ))
    (large : q ≤ √(2*densityE x)) (hq : 0 ≤ q) :
    0.4601*(1+q) ≤ x := by
  have a : x ∈ Icc 0 (1/2 : ℝ) := ⟨by linarith [hx.1], hx.2⟩
  have b : p ∈ Icc 0 (1/2 : ℝ) := ⟨by linarith, hx.1.trans hx.2⟩
  have l := (abs_le.mp (density_sqrt_compare a b)).2
  rw [hz, mul_zero, Real.sqrt_zero, mul_zero, sub_zero,
    abs_of_nonpos (sub_nonpos.mpr hx.1), neg_sub] at l
  linarith only [l, mul_le_mul_of_nonneg_left large b.1,
    mul_le_mul_of_nonneg_right hp (add_nonneg zero_le_one hq)]

end Theory.KitaevCut.Trial.Envelope
