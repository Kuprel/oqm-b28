import SlopeForm

/-!
# A secant bound for every real parameter in a cell

A lower bound at c and an upper bound at b control every secant on
[a,b]. A finite chain of such cells gives strict increase on its union.
-/

set_option autoImplicit false
namespace Theory.KitaevPauli.Ring.Slope
open Set
noncomputable section

variable {n : ℕ} {a b c x y lo hi : ℝ}

theorem secant (h : 0 < a) (hxy : x < y) (hax : a ≤ x) (hyb : y ≤ b)
    (hbc : b < c) (hb : cost n b ≤ hi) (hc : lo ≤ cost n c)
    (hgap : 0 < lo - hi + 2 * count n * a * (c-b)) :
    value n x < value n y := by
  have hx := h.trans_le hax
  have hxb := hxy.trans_le hyb
  have hh : 0 < cost n c - cost n b + 2 * count n * a * (c-b) := by linarith
  have hb' : 0 < cost n b - cost n x + 2 * count n * a * (b-x) := by
    apply pos_of_mul_pos_right _ (sub_nonneg.mpr hbc.le)
    have h₁ := three n hx hxb.le hbc.le
    have h₂ := mul_pos (sub_pos.mpr hxb) hh
    linear_combination h₁ + h₂
  have hy' : 0 < cost n y - cost n x + 2 * count n * a * (y-x) := by
    apply pos_of_mul_pos_right _ (sub_nonneg.mpr hxb.le)
    have h₁ := three n hx hxy.le hyb
    have h₂ := mul_pos (sub_pos.mpr hxy) hb'
    linear_combination h₁ + h₂
  have hn : 0 ≤ count n := by unfold count; positivity
  have he := mul_nonneg (mul_nonneg hn (sub_nonneg.mpr hxy.le))
    (show 0 ≤ x+y-2*a by linarith)
  unfold cost at hy'
  linear_combination hy' + he

theorem join {f : ℝ → ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (h : StrictMonoOn f (Icc a b)) (k : StrictMonoOn f (Icc b c)) :
    StrictMonoOn f (Icc a c) := by
  intro x hx y hy hxy
  rcases le_or_gt y b with hyb | hby
  · exact h ⟨hx.1, hxy.le.trans hyb⟩ ⟨hy.1, hyb⟩ hxy
  rcases le_or_gt b x with hbx | hxb
  · exact k ⟨hbx, hx.2⟩ ⟨hby.le, hy.2⟩ hxy
  exact (h ⟨hx.1,hxb.le⟩ ⟨hab, le_rfl⟩ hxb).trans
    (k ⟨le_rfl, hbc⟩ ⟨hby.le,hy.2⟩ hby)

end
end Theory.KitaevPauli.Ring.Slope
