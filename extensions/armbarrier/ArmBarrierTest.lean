import ArmBarrierStrip

/-! Fixed-level and narrow-interval criteria for a single transition. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Theory.KitaevCut.ArmBarrier
open ArmDrop Matrix Filter Set Join KitaevLimit Splice Theory.KitaevCut.Localization
open scoped Topology Real
noncomputable section

variable {n : ℕ} {t a r s p x y K c b : ℝ} {u v : Cube n → ℝ}
variable {H R : ℝ}

variable (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
include hp

theorem affine_necessary (h : ¬ ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0)
    (hr : ∀ x ∈ band, 0 < H+R*x ∧ 1/2 ≤ (H+R*x)^2) :
    ∀ᶠ n in atTop, ∃ t ∈ band, ∃ w : Cube n → ℝ,
      Good (arm t n) w (H+R*t) ∧ slope w ≤ R := by
  obtain ⟨a,ha,hh⟩ := pair hp h
  have ha' := rootLimit_mem.1.trans_lt ha.1
  have hband : ∀ x ∈ Icc a lastLimit, x ∈ band :=
    fun x hx => window ⟨ha.1.trans_le hx.1,hx.2⟩
  have hpos : ∀ x ∈ Icc a lastLimit, 0 < H+R*x :=
    fun x hx => (hr x (hband x hx)).1
  have hend := (hr lastLimit (hband _ ⟨ha.2.le,le_rfl⟩)).2
  filter_upwards [many ha' ha.2 hh lastLimit_zero hpos hend] with n hn
  obtain ⟨t,ht,hne⟩ := hn
  exact ⟨t,hband t ⟨ht.1.le,ht.2⟩,hne⟩

theorem fixed_necessary (h : ¬ ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0)
    (hh : 0 < H) (hs : 1/2 ≤ H^2) :
    ∀ᶠ n in atTop, ∃ t ∈ band, ∃ w : Cube n → ℝ,
      Good (arm t n) w H ∧ slope w ≤ 0 := by
  simpa only [zero_mul,add_zero] using
    affine_necessary hp (H:=H) (R:=0) h (fun _ _ => by simpa using And.intro hh hs)

theorem necessary {ε : ℝ} (h : ¬ ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0)
    (hh : 0 < H) (hs : 1/2 ≤ H^2) (hk : 0 < K) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∃ t ∈ band, ∃ u : Cube n → ℝ, ∃ s ∈ Ioo H (H+ε),
      Good (arm t n) u s ∧ slope u ≤ -K := by
  obtain ⟨a,ha,hh'⟩ := pair hp h
  have ha' := rootLimit_mem.1.trans_lt ha.1
  filter_upwards [steep_strip ha' ha.2 hh' lastLimit_zero hh hs hk he] with n hn
  obtain ⟨t,ht,hne⟩ := hn
  exact ⟨t,window ⟨ha.1.trans ht.1,ht.2.le⟩,hne⟩

theorem single_affine (hr : ∀ x ∈ band, 0 < H+R*x ∧ 1/2 ≤ (H+R*x)^2)
    (hc : ∃ᶠ n in atTop, ∀ t ∈ band, ∀ u, Good (arm t n) u (H+R*t) → R < slope u) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  by_contra h
  obtain ⟨_,hn,t,ht,u,hu,hw⟩ := (hc.and_eventually (affine_necessary hp h hr)).exists
  exact hw.not_gt (hn t ht u hu)

theorem single_fixed (hh : 0 < H) (hs : 1/2 ≤ H^2)
    (hc : ∃ᶠ n in atTop, ∀ t ∈ band, ∀ u, Good (arm t n) u H → 0 < slope u) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  by_contra h
  obtain ⟨_,hn,t,ht,u,hu,hw⟩ := (hc.and_eventually (fixed_necessary hp h hh hs)).exists
  exact hw.not_gt (hn t ht u hu)

theorem single {ε : ℝ} (hh : 0 < H) (hs : 1/2 ≤ H^2) (he : 0 < ε) (B : ℝ)
    (hc : ∃ᶠ n in atTop, ∀ t ∈ band, ∀ u, ∀ s ∈ Ioo H (H+ε),
      Good (arm t n) u s → B ≤ slope u) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  by_contra h
  have hK : 0 < max 1 (1-B) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨_,hn,t,ht,u,s,hs',hu,hw⟩ := (hc.and_eventually (necessary hp h hh hs hK he)).exists
  linarith only [le_max_right 1 (1-B),hw,hn t ht u s hs' hu]

end
end Theory.KitaevCut.ArmBarrier
