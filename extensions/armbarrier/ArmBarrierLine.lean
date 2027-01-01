import ArmBarrierFirst

/-! A one-sided crossing at an affine level. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Theory.KitaevCut.ArmBarrier
open ArmDrop Matrix Filter Set Join KitaevLimit Splice Theory.KitaevCut.Localization
open scoped Topology Real
noncomputable section

variable {n : ℕ} {t a r s p x y K c b : ℝ} {u v : Cube n → ℝ}
variable {H R : ℝ}

theorem tangent (ht : a < t) (ht' : 0 < t) (hu : Good (arm t n) u s)
    (he : s = H+R*t) (h : ∀ x ∈ Ico a t, (H+R*x)^2 < q (arm x n) u) :
    slope u ≤ R := by
  have hs := ht'.trans_le (signed_lower ht' hu)
  have h1 : 2*s*(slope u-R) ≤ 0 := by
    apply left_limit (sub_pos.mpr ht) (weight_pos n)
    intro x hx hd
    have h2 := h (t-x) ⟨by linarith,by linarith⟩
    rw [trial hu, show H+R*(t-x) = s-R*x by linarith only [he]] at h2
    apply (mul_le_mul_iff_right₀ hx).mp
    linarith only [h2,sq_nonneg (R*x)]
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right h1 (by positivity))

theorem line (ha : 0 < a) (hab : a < b)
    (hu : Good (arm a n) u s) (hv : Good (arm b n) v r)
    (hh : ∀ x ∈ Icc a b, 0 < H+R*x)
    (hl : H+R*a < s) (hr : r ≤ H+R*b) :
    ∃ t ∈ Ioc a b, ∃ w, Good (arm t n) w (H+R*t) ∧ slope w ≤ R := by
  have hl' := pow_lt_pow_left₀ hl (hh _ ⟨le_rfl,hab.le⟩).le (by decide : 2 ≠ 0)
  have hr' := pow_le_pow_left₀ ((ha.trans hab).le.trans (signed_lower (ha.trans hab) hv)) hr 2
  obtain ⟨t,ht,w,z,hw,he,hmin⟩ := hit ha hab
    (g:=fun x => (H+R*x)^2) (by fun_prop) hu hv hl' hr'
  have he' : z = H+R*t := by
    have h₁ := ha.trans_le (ht.1.le.trans (signed_lower (ha.trans ht.1) hw))
    have h₂ := hh t ⟨ht.1.le,ht.2⟩
    exact (sq_eq_sq₀ h₁.le h₂.le).mp he
  exact ⟨t,ht,w,he' ▸ hw,tangent ht.1 (ha.trans ht.1) hw he' hmin⟩

theorem many (ha : 0 < a) (hab : a < b) (hh : 0 < bulk a) (hz : bulk b = 0)
    (hpos : ∀ x ∈ Icc a b, 0 < H+R*x) (hr : 1/2 ≤ (H+R*b)^2) :
    ∀ᶠ n in atTop, ∃ t ∈ Ioc a b, ∃ w : Cube n → ℝ,
      Good (arm t n) w (H+R*t) ∧ slope w ≤ R := by
  obtain ⟨N,hN⟩ := positive_growth ha hh ((H+R*a)/a)
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨u,s,hu⟩ := exists_arm ha n
  obtain ⟨v,r,hv⟩ := exists_arm (ha.trans hab) n
  apply line ha hab hu hv hpos
  · rw [ratio ha hu,mul_comm a (1+_),← div_lt_iff₀ ha]
    linarith only [hN n hn u s hu]
  · exact le_of_sq_le_sq ((Splice.strict (ha.trans hab) hz hv).le.trans hr)
      (hpos _ ⟨hab.le,le_rfl⟩).le

end
end Theory.KitaevCut.ArmBarrier
