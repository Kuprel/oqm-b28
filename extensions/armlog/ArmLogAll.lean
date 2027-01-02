import ArmLogWindow

/-! One sufficiently long chain has an obstruction in every smaller height interval. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Theory.KitaevCut.ArmLog
open ArmDrop Matrix Filter Set Join KitaevLimit Splice Theory.KitaevCut.Localization
open scoped Topology Real
noncomputable section

variable {n : ℕ} {t a r s p x y K c b : ℝ} {u v : Cube n → ℝ}
variable {H R : ℝ}

variable {L U : ℝ}
def falling (n : ℕ) (L U R : ℝ) :=
  ∃ t ∈ band, ∃ w : Cube n → ℝ, ∃ z, Good (arm t n) w z ∧
    z ∈ Ioo L U ∧ slope w ≤ -R*z

variable (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
include hp

theorem simultaneous (h : ¬ ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) (hk : 0 < K) :
    ∃ c > 0, ∀ᶠ n in atTop, ∀ L U : ℝ, 0 < L → 1/2 ≤ L^2 → L < U →
      U ≤ c * √(ArmDrop.weight n) → falling n L U (K * Real.log (U/L)) := by
  obtain ⟨a,ha,b,hb,hh,hz,_⟩ := ArmMap.failure hp h (x := 1/K) (by positivity)
  have ha' : 0 < (a:ℝ) := lt_trans (by norm_num) ha.1
  have hb' := ha'.trans hb.1
  have hx : K * (b-a) < 1 := by
    rw [mul_comm,← lt_div_iff₀ hk]
    linarith only [hb.2.trans_le (min_le_left _ _)]
  obtain ⟨c,hc,he⟩ := height ha' hh
  refine ⟨c,hc,?_⟩
  filter_upwards [he] with n hn
  intro L U hL hl hlt hU
  obtain ⟨u,s,hu⟩ := exists_arm ha' n
  obtain ⟨v,r,hv⟩ := exists_arm hb' n
  have hr : r < L := by nlinarith only [hL,hl,Splice.strict hb' hz hv]
  obtain ⟨t,ht,w,z,hw,hi,hs⟩ := window ha' hb.1 hk hx hu hv hL hlt
    (hU.trans (hn u s hu).le) hr
  exact ⟨t,⟨ha.1.trans ht.1,ht.2.trans (hb.2.trans_le (min_le_right _ _))⟩,w,z,hw,hi,hs⟩

theorem single (hk : 0 < K)
    (h : ∀ c > (0:ℝ), ∃ᶠ n in atTop, ∃ L U : ℝ,
      0 < L ∧ 1/2 ≤ L^2 ∧ L < U ∧ U ≤ c * √(ArmDrop.weight n) ∧
      ¬ falling n L U (K * Real.log (U/L))) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  by_contra hf
  obtain ⟨c,hc,he⟩ := simultaneous hp hf hk
  obtain ⟨n,⟨L,U,hL,hl,hlt,hU,hN⟩,hn⟩ := ((h c hc).and_eventually he).exists
  exact hN (hn L U hL hl hlt hU)

end
end Theory.KitaevCut.ArmLog
