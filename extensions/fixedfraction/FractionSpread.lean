import FractionSecant

/-!
# A fixed interval of mark fractions across all sufficiently large cuts
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Fraction
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding PairDecay Saddle Band
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

def slopeBound (f : ℝ → ℝ) (a b t : ℝ) :=
  t * (f b - f a) / ((b-a) * f t)

theorem slope_limit (ha : 0 < a) (hab : a < b) (ht : 0 < t) :
    Tendsto (fun n => slopeBound (growth n) a b t) atTop (𝓝 (slopeBound pressure a b t)) := by
  have hp := (mul_pos (sub_pos.mpr hab) (positive ht)).ne'
  have h := (((rate_limit (ha.trans hab)).sub (rate_limit ha)).const_mul t).div
    ((rate_limit ht).const_mul (b-a)) hp
  refine h.congr' (Eventually.of_forall fun n => ?_)
  simp only [rate,slopeBound,Pi.div_apply]
  rw [← sub_div,← mul_div_assoc,← mul_div_assoc,div_div_div_cancel_right₀ (by positivity)]

theorem separate (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    slopeBound pressure a b a < slopeBound pressure a b b := by
  have hb₀ := ha.trans hab
  have h := sub_pos.mpr (pressure_lt ha hab (hab.trans hb))
  have he := mul_lt_mul_of_pos_right (pressure_ratio ha hab hb) (mul_pos h (sub_pos.mpr hab))
  rw [slopeBound,slopeBound,div_lt_div_iff₀
    (mul_pos (sub_pos.mpr hab) (positive ha)) (mul_pos (sub_pos.mpr hab) (positive hb₀))]
  linarith only [he]

theorem bridges (ha : 0 < a) (hab : a < b) (n : ℕ) :
    density n a ≤ slopeBound (growth n) a b a ∧
    slopeBound (growth n) a b b ≤ density n b := by
  have hb := ha.trans hab
  have hd := sub_pos.mpr hab
  have h1 : a * ((b-a) * marks (mode n a)) ≤ a * (growth n b-growth n a) := by
    apply mul_le_mul_of_nonneg_left _ ha.le
    linarith only [support hb (mode_good ha n).unit,hit ha (mode_good ha n)]
  have h2 : b * (growth n b-growth n a) ≤ b * ((b-a) * marks (mode n b)) := by
    apply mul_le_mul_of_nonneg_left _ hb.le
    linarith only [support ha (mode_good hb n).unit,hit hb (mode_good hb n)]
  constructor
  · rw [density_eq,slopeBound,div_le_div_iff₀ (growth_pos ha n) (mul_pos hd (growth_pos ha n))]
    linarith only [mul_le_mul_of_nonneg_right h1 (growth_pos ha n).le]
  · rw [density_eq,slopeBound,div_le_div_iff₀ (mul_pos hd (growth_pos hb n)) (growth_pos hb n)]
    linarith only [mul_le_mul_of_nonneg_right h2 (growth_pos hb n).le]

theorem spread (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    ∃ x y : ℝ, 0 < x ∧ x < y ∧ y < 1 ∧
      ∀ᶠ n in atTop, density n a < x ∧ y < density n b := by
  obtain ⟨x,hx,hx'⟩ := exists_between (separate ha hab hb)
  obtain ⟨y,hy,hy'⟩ := exists_between hx'
  have h : ∀ᶠ n in atTop, density n a < x ∧ y < density n b := by
    filter_upwards [(slope_limit ha hab ha).eventually (Iio_mem_nhds hx),
      (slope_limit ha hab (ha.trans hab)).eventually (Ioi_mem_nhds hy')] with n hu hv
    exact ⟨lt_of_le_of_lt (bridges ha hab n).1 hu,lt_of_lt_of_le hv (bridges ha hab n).2⟩
  obtain ⟨n,⟨hn₁,hn₂⟩,hn⟩ := (h.and (eventually_gt_atTop 0)).exists
  exact ⟨x,y,(density_pos hn ha).trans hn₁,hy,hn₂.trans (density_lt (ha.trans hab) n),h⟩

end
end Theory.KitaevCut.Fraction
