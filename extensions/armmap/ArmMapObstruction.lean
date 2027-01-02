import ArmMapCover

/-! Any return to positive energy blocks all maps, even across arbitrarily short gaps. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Theory.KitaevCut.ArmMap
open ArmDrop Matrix Filter Set Join KitaevLimit Splice Theory.KitaevCut.Localization
open scoped Topology Real
noncomputable section

variable {n : ℕ} {t a r s p x y K c b : ℝ} {u v : Cube n → ℝ}
variable {H R : ℝ}

variable {m : ℕ} {w : Cube m → ℝ}
theorem large (ha : 0 < a) (hh : 0 < bulk a) (hz : bulk b = 0) (hb : 0 < b) :
    ∃ c > 0, ∀ᶠ n in atTop, ∀ (m : ℕ) (K : ℝ), Upper a b K n m → c * √(ArmDrop.weight n) < K := by
  obtain ⟨c,hc,hcl⟩ := exists_between (level_pos ha hh)
  have ht : Tendsto (fun n => a * (signal a n / √(ArmDrop.weight n))) atTop (𝓝 (level a)) :=
    (signal_limit ha).const_mul a
  refine ⟨c,hc,?_⟩
  filter_upwards [ht.eventually (Ioi_mem_nhds hcl)] with n hn
  intro m K h
  obtain ⟨u,s,hu⟩ := exists_arm ha n
  obtain ⟨w,r,hw,hr⟩ := negative_of_zero hb hz m
  apply lt_of_lt_of_le _ (bound ha hb hu hw h hr.le)
  rw [signed_signal ha hu]
  exact (lt_div_iff₀ (Real.sqrt_pos.mpr (weight_pos n))).mp (by
    rw [mul_div_assoc];exact hn)

def band := Ioo (49/500 : ℝ) (87/500)

def edge (a x : ℝ) := min (a+x) (87/500)

theorem failure (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
    (h : ¬ ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) (hx : 0 < x) :
    ∃ q : ℚ, (q:ℝ) ∈ band ∧ ∃ b ∈ Ioo (q:ℝ) (edge q x),
      0 < bulk q ∧ bulk b = 0 ∧
      ∃ c > 0, ∀ᶠ n in atTop, ∀ (m : ℕ) (K : ℝ), Upper q b K n m → c * √(ArmDrop.weight n) < K := by
  obtain ⟨a,ha,hh⟩ := ArmDrop.pair hp h
  have hp' := rootLimit_mem.1.trans_lt ha.1
  obtain ⟨b,⟨hab,hbl⟩,hz,hp''⟩ := ArmBarrier.ending hp' ha.2 hh lastLimit_zero
  obtain ⟨q,hq,hqb⟩ := exists_rat_btwn (max_lt hab (sub_lt_self b hx))
  obtain ⟨haq,hxq⟩ := max_lt_iff.mp hq
  have ht := hp'' q ⟨haq.le,hqb⟩
  have hw := ArmDrop.window (x := b) ⟨ha.1.trans hab,hbl⟩
  refine ⟨q,ArmDrop.window ⟨ha.1.trans haq,hqb.le.trans hbl⟩,b,⟨hqb,?_⟩,ht,hz,
    large (hp'.trans haq) ht hz (hp'.trans hab)⟩
  exact lt_min (by linarith) hw.2

theorem diverges (hc : 0 < c) (K : ℝ) :
    ∀ᶠ n in atTop, K ≤ c * √(ArmDrop.weight n) := by
  have hw : Tendsto ArmDrop.weight atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  filter_upwards [(Real.tendsto_sqrt_atTop.comp hw).eventually (eventually_ge_atTop (K/c))]
    with n hn
  rw [mul_comm]
  exact (div_le_iff₀ hc).mp hn

end
end Theory.KitaevCut.ArmMap
