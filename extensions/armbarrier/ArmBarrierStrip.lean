import ArmBarrierEnding

/-! A negative slope of prescribed magnitude in a fixed interval of signed values. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Theory.KitaevCut.ArmBarrier
open ArmDrop Matrix Filter Set Join KitaevLimit Splice Theory.KitaevCut.Localization
open scoped Topology Real
noncomputable section

variable {n : ℕ} {t a r s p x y K c b : ℝ} {u v : Cube n → ℝ}
variable {H R : ℝ}

theorem near {ε : ℝ} (ha : 0 < a) (hab : a < b)
    (hp : ∀ x ∈ Ico a b, 0 < bulk x) (hz : bulk b = 0)
    (hh : 0 < H) (hs : 1/2 ≤ H^2) (hk : 0 < K) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∃ t ∈ Ioo a b, b-t < ε ∧ ∃ u : Cube n → ℝ,
      Good (arm t n) u (H+K*(b-t)) ∧ H+K*(b-t) < H+ε ∧ slope u ≤ -K := by
  obtain ⟨y,hy,hδ⟩ := short hab (show 0 < min ε (ε/K) by positivity)
  have hy' := ha.trans hy.1
  have hh' : ∀ x ∈ Icc y b, 0 < (H+K*b)+(-K)*x := by
    intro x hx
    linarith only [hh,mul_le_mul_of_nonneg_left hx.2 hk.le]
  have hr : 1/2 ≤ ((H+K*b)+(-K)*b)^2 := by
    rwa [show H+K*b + -K*b = H by ring]
  filter_upwards [many hy' hy.2 (hp y ⟨hy.1.le,hy.2⟩) hz hh' hr] with n hn
  obtain ⟨t,ht,u,hu,hw⟩ := hn
  rw [show H+K*b + -K*t = H+K*(b-t) by ring] at hu
  have htb : t < b := by
    apply ht.2.lt_of_ne
    intro ht'
    subst t
    have hf := Splice.strict (ha.trans hab) hz hu
    simp only [sub_self,mul_zero,add_zero] at hf
    exact hs.not_gt hf
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hδ
  have h₃ := ht.1
  refine ⟨t,⟨hy.1.trans h₃,htb⟩,by linarith,u,hu,?_,hw⟩
  linarith only [(lt_div_iff₀ hk).mp h₂,mul_lt_mul_of_pos_left h₃ hk]

theorem steep_strip {ε : ℝ} (ha : 0 < a) (hab : a < b) (hp : 0 < bulk a)
    (hz : bulk b = 0) (hh : 0 < H) (hs : 1/2 ≤ H^2) (hk : 0 < K) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∃ t ∈ Ioo a b, ∃ u : Cube n → ℝ, ∃ s ∈ Ioo H (H+ε),
      Good (arm t n) u s ∧ slope u ≤ -K := by
  obtain ⟨d,hd,hz',hp'⟩ := ending ha hab hp hz
  filter_upwards [near ha hd.1 hp' hz' hh hs hk he] with n hn
  obtain ⟨t,ht,_,u,hu,hl,hw⟩ := hn
  exact ⟨t,⟨ht.1,ht.2.trans_le hd.2⟩,u,_,⟨lt_add_of_pos_right _ (mul_pos hk
    (sub_pos.mpr ht.2)),hl⟩,hu,hw⟩

end
end Theory.KitaevCut.ArmBarrier
