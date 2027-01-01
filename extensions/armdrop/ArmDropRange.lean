import ArmDropLimit
import Interval98Bracket

/-! A return to positive density gives an interval with falling endpoint values. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Theory.KitaevCut.ArmDrop
open Matrix Filter Set Join KitaevLimit Splice Theory.KitaevCut.Localization
open scoped Topology Real
noncomputable section

variable {n : ℕ} {t a r s p x y K c b : ℝ} {u v : Cube n → ℝ}

theorem pair (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
    (h : ¬ ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) :
    ∃ a ∈ Ioo rootLimit lastLimit, 0 < bulk a := by
  push Not at h
  obtain ⟨α,hα,hn⟩ := h
  have hlt : α < 1/(2+rootLimit) :=
    lt_of_not_ge fun hx => hn (density_zero_root_interval hx hα.2)
  have hgt : p < α := hα.1.lt_of_ne (fun he => hn (he ▸ hp.1.2))
  have ht := rootLimit_mem.1
  have hr := ht.trans rootLimit_le_lastLimit
  rw [first_zero_eq hp] at hgt
  have hpos : 0 < α := lt_trans (by positivity) hgt
  have hne : 0 < densityE α := (density_nonneg ⟨hpos.le,hα.2⟩).lt_of_ne hn.symm
  refine ⟨(1-2*α)/α,⟨?_,?_⟩,?_⟩
  · rw [lt_div_iff₀ hpos]
    linarith only [(lt_div_iff₀ (by positivity : 0 < 2+rootLimit)).mp hlt]
  · rw [div_lt_iff₀ hpos]
    linarith only [(div_lt_iff₀ (by positivity : 0 < 2+lastLimit)).mp hgt]
  · rwa [bulk,of_coupling hpos]

theorem window (hx : x ∈ Ioc rootLimit lastLimit) :
    x ∈ Ioo (49/500 : ℝ) (87/500) :=
  ⟨Count.Interval98.limit_lower.trans_lt hx.1,lt_of_le_of_lt hx.2 (by
    linarith only [Count.Interval98.bracket.2.2.1])⟩

theorem interval (ha : 0 < a) (hab : a < b) (hh : 0 < bulk a) (hz : bulk b = 0)
    (hk : 1 ≤ K) :
    ∃ c > 0, ∀ᶠ n in atTop, ∃ t ∈ Ioc a b, ∃ u s, Good (arm t n) u s ∧
      c * √(weight n) < s ∧ slope u < -K*s := by
  have hb := ha.trans hab
  obtain ⟨c,hc,h⟩ := choose_shift ha hb hh hz K
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with n hn
  obtain ⟨u,s,hu⟩ := exists_arm ha n
  obtain ⟨v,r,hv⟩ := exists_arm hb n
  apply finite ha hab.le hc hk hu hv
  rw [← cost_eq hb hv,← cost_eq ha hu]
  exact mul_lt_mul_of_pos_right hn (weight_pos n)

end
end Theory.KitaevCut.ArmDrop
