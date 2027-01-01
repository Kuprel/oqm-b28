import ArmDropRange

/-! A single-transition test allowing a loss linear in the signed value. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Theory.KitaevCut.ArmDrop
open Matrix Filter Set Join KitaevLimit Splice Theory.KitaevCut.Localization
open scoped Topology Real
noncomputable section

variable {n : ℕ} {t a r s p x y K c b : ℝ} {u v : Cube n → ℝ}

def band : Set ℝ := Ioo (49/500) (87/500)

theorem large (hc : 0 < c) (H : ℝ) :
    ∀ᶠ n in atTop, H < c * √(weight n) := by
  have h : Tendsto (fun n : ℕ => weight n) atTop atTop :=
    tendsto_atTop_mono (fun n : ℕ => show (n : ℝ) ≤ weight n by unfold weight; linarith)
      tendsto_natCast_atTop_atTop
  filter_upwards [(Real.tendsto_sqrt_atTop.comp h).eventually (eventually_gt_atTop (H/c))]
    with n hn
  rw [mul_comm,← div_lt_iff₀ hc]
  exact hn

variable (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
include hp

theorem necessary (h : ¬ ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) (hk : 1 ≤ K) :
    ∃ c > 0, ∀ᶠ n in atTop, ∃ t ∈ band, ∃ u s, Good (arm t n) u s ∧
      c * √(weight n) < s ∧ slope u < -K*s := by
  obtain ⟨a,ha,hh⟩ := pair hp h
  have ha' := rootLimit_mem.1.trans_lt ha.1
  obtain ⟨c,hc,hd⟩ := interval ha' ha.2 hh lastLimit_zero hk
  refine ⟨c,hc,?_⟩
  filter_upwards [hd] with n hn
  obtain ⟨t,ht,u,s,hu,he⟩ := hn
  exact ⟨t,window ⟨ha.1.trans ht.1,ht.2⟩,u,s,hu,he⟩

theorem strong (h : ¬ ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) (K C H : ℝ) :
    ∀ᶠ n in atTop, ∃ t ∈ band, ∃ u s, Good (arm t n) u s ∧
      H < s ∧ slope u < -K*s-C := by
  obtain ⟨c,hc,hd⟩ := necessary hp h (le_max_left 1 (K+1))
  filter_upwards [hd,large hc (max (max H C) 0)] with n hn hl
  obtain ⟨t,ht,u,s,hu,hs,hg⟩ := hn
  obtain ⟨h1,h2⟩ := max_lt_iff.mp (hl.trans hs)
  obtain ⟨h3,h4⟩ := max_lt_iff.mp h1
  refine ⟨t,ht,u,s,hu,h3,?_⟩
  linarith only [hg,h4,mul_le_mul_of_nonneg_right (le_max_right 1 (K+1)) h2.le]

theorem single (K C H : ℝ)
    (hb : ∃ᶠ n in atTop, ∀ t ∈ band, ∀ u s, Good (arm t n) u s →
      H < s → -K*s-C ≤ slope u) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  by_contra h
  obtain ⟨_,hn,t,ht,u,s,hu,hs,hg⟩ := (hb.and_eventually (strong hp h K C H)).exists
  exact hg.not_ge (hn t ht u s hu hs)

theorem single_scaled (K : ℝ) (hk : 1 ≤ K)
    (hb : ∀ c > 0, ∃ᶠ n in atTop, ∀ t ∈ band, ∀ u s, Good (arm t n) u s →
      c * √(weight n) < s → -K*s ≤ slope u) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  by_contra h
  obtain ⟨c,hc,hd⟩ := necessary hp h hk
  obtain ⟨_,hn,t,ht,u,s,hu,hs,hg⟩ := ((hb c hc).and_eventually hd).exists
  exact hg.not_ge (hn t ht u s hu hs)

end
end Theory.KitaevCut.ArmDrop
