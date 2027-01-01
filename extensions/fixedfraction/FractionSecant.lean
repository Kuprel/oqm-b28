import FractionRate

/-!
# Strict inequalities for the limiting slope bounds
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Fraction
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding PairDecay Saddle Band
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

theorem bends (ha : 0 < a) (hab : a < b) (hbc : b < c) (n : ℕ) :
    (rate n b - rate n a) * (c-b) ≤ (rate n c - rate n b) * (b-a) := by
  have hb := ha.trans hab
  have hu := mode_good hb n
  have h1 := support ha hu.unit
  have h2 := support (hb.trans hbc) hu.unit
  have he := hit hb hu
  have hf : growth n b - growth n a ≤ (b-a) * marks (mode n b) := by
    linarith only [he,h1]
  have hg : (c-b) * marks (mode n b) ≤ growth n c - growth n b := by
    linarith only [he,h2]
  unfold rate
  rw [← sub_div,← sub_div,div_mul_eq_mul_div,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_right hf (sub_nonneg.mpr hbc.le),
    mul_le_mul_of_nonneg_right hg (sub_nonneg.mpr hab.le)]

theorem secant (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    (pressure b - pressure a) * (c-b) ≤ (pressure c - pressure b) * (b-a) :=
  le_of_tendsto_of_tendsto
    (((rate_limit (ha.trans hab)).sub (rate_limit ha)).mul_const (c-b))
    (((rate_limit ((ha.trans hab).trans hbc)).sub (rate_limit (ha.trans hab))).mul_const (b-a))
    (Eventually.of_forall (bends ha hab hbc))

theorem pressure_lt (ha : 0 < a) (hab : a < b) (ha' : a < 1) :
    pressure a < pressure b := by
  have hl : pressure (a/2) < pressure a := by
    nlinarith only [upper (a/2),lower ha,ha,mul_lt_mul_of_pos_left ha' ha]
  have h := secant (a:=a/2) (by positivity) (by linarith : a/2 < a) hab
  have hh := (mul_pos (sub_pos.mpr hl) (sub_pos.mpr hab)).trans_le h
  exact sub_pos.mp (pos_of_mul_pos_left hh (by linarith))

theorem pressure_ratio (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    a * pressure b < b * pressure a := by
  have h := secant ha hab (by linarith : b < 2)
  have hl : a * pressure 2 < 2 * pressure a := by
    linarith only [mul_le_mul_of_nonneg_left (upper 2) ha.le,lower ha,hab,hb]
  apply lt_of_mul_lt_mul_right _ (by linarith : 0 ≤ 2-a)
  linarith only [mul_le_mul_of_nonneg_left h ha.le,
    mul_lt_mul_of_pos_right hl (sub_pos.mpr hab)]

end
end Theory.KitaevCut.Fraction
