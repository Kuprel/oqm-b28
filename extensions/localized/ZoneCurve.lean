import Kitaev.Cut.Step

/-! A rational parametrization with a smaller upper bound on the squared chord. -/
set_option autoImplicit false
namespace Theory.KitaevCut.Zone
noncomputable section

def a (u : ℝ) : ℝ := 186-10*(1+u)^2
def b (u : ℝ) : ℝ := 73*(1+u)
def den (u : ℝ) : ℝ := a u^2 + b u^2
def sn (u : ℝ) : ℝ := 2*b u*a u/den u
def cs (u : ℝ) : ℝ := (a u^2-b u^2)/den u
def angle (w z : ℝ) : ℝ := sn (clip (z/w))^2

theorem den_pos (u : ℝ) : 0 < den u := by
  have e : den u = 34596+1609*(1+u)^2+100*((1+u)^2)^2 := by unfold den a b; ring
  rw [e]; positivity

theorem slope (u : ℝ) : 146*(186+10*(1+u)^2) ≤ 0.789 * den u := by
  have e : 0.789 * den u - 146*(186+10*(1+u)^2) =
      78.9*((1+u)^2-190499/157800)^2 +
      (0.789*34596 -146*186 - 78.9*(190499/157800)^2) := by
    unfold den a b
    ring
  rw [← sub_nonneg, e]
  exact add_nonneg (by positivity) (by norm_num)

theorem circle (u : ℝ) : sn u^2 + cs u^2 = 1 := by
  rw [sn, cs, div_pow, div_pow, ← add_div, div_eq_iff (by have := den_pos u; positivity)]
  unfold den
  ring

theorem chord (u v : ℝ) :
    (sn u - sn v)^2 + (cs u - cs v)^2 ≤ 0.6226 * (u-v)^2 := by
  have hu := den_pos u
  have hv := den_pos v
  have e : (sn u - sn v)^2 + (cs u - cs v)^2 =
      (2*(b u*a v-b v*a u))^2/(den u*den v) := by
    rw [sn, sn, cs, cs, div_sub_div _ _ hu.ne' hv.ne', div_sub_div _ _ hu.ne' hv.ne',
      div_pow, div_pow, ← add_div, div_eq_div_iff (by positivity) (by positivity)]
    unfold den; ring
  rw [e, div_le_iff₀ (by positivity), show 2*(b u*a v-b v*a u) =
    146*(186+10*(1+u)*(1+v))*(u-v) by unfold a b; ring, mul_pow]
  have l : (146*(186+10*(1+u)*(1+v)))^2 ≤ 146*(186+10*(1+u)^2) * (146*(186+10*(1+v)^2)) := by
    nlinarith [sq_nonneg (u-v)]
  have h := mul_le_mul (slope u) (slope v) (by positivity) (by positivity)
  have q : (0.789:ℝ)*den u*(0.789*den v) ≤ 0.6226 * (den u*den v) := by nlinarith
  convert mul_le_mul_of_nonneg_right (l.trans (h.trans q)) (sq_nonneg (u-v)) using 1
  ring

theorem bounds {u : ℝ} (h : -1 ≤ u ∧ u ≤ 1) : 0 ≤ b u ∧ b u ≤ a u := by
  have t : (1+u)^2 ≤ 4 := by nlinarith [h.1, h.2]
  unfold b a
  constructor <;> linarith [h.1, h.2]

theorem sn_pos {u : ℝ} (h : -1 ≤ u ∧ u ≤ 1) : 0 ≤ sn u :=
  div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (bounds h).1) ((bounds h).1.trans (bounds h).2)) (den_pos _).le

theorem cs_pos {u : ℝ} (h : -1 ≤ u ∧ u ≤ 1) : 0 ≤ cs u :=
  div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (bounds h).1 (bounds h).2 _)) (den_pos _).le

theorem sn_mono {u v : ℝ} (hu : -1 ≤ u) (hv : v ≤ 1) (h : u ≤ v) : sn u ≤ sn v := by
  rw [sn, sn, div_le_div_iff₀ (den_pos u) (den_pos v), ← sub_nonneg, show
    2*b v*a v*den u - 2*b u*a u*den v = 2*(b v*a u - b u*a v)*(a u*a v - b u*b v)
    by unfold den; ring]
  have h1 := bounds ⟨hu,h.trans hv⟩
  have h2 := bounds ⟨hu.trans h,hv⟩
  have e : b v*a u - b u*a v = 73*(186+10*(1+u)*(1+v))*(v-u) := by unfold b a; ring
  rw [e]
  have f : 0 ≤ 1+u := by linarith
  have g : 0 ≤ 1+v := by linarith
  have l : 0 ≤ v-u := sub_nonneg.mpr h
  exact mul_nonneg (by positivity) (sub_nonneg.mpr (mul_le_mul h1.2 h2.2 h2.1 (h1.1.trans h1.2)))

theorem angle_mono {w z y : ℝ} (hw : 0 < w) (h : z ≤ y) : angle w z ≤ angle w y :=
  pow_le_pow_left₀ (sn_pos (clip_mem _)) (sn_mono (clip_mem _).1 (clip_mem _).2
    (clip_mono (div_le_div_of_nonneg_right h hw.le))) 2

end
end Theory.KitaevCut.Zone
