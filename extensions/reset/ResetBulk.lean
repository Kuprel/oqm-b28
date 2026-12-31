import ResetSecant

/-!
# Recovering the bulk energy from a projection at one empty site
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Reset
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y α β : ℝ}

def scale (α β : ℝ) :=
  parameter α * parameter β * (1 + parameter α) * 2 /
    ((parameter α - parameter β) * (1-2*β)^2)

theorem scale_pos (ha : α ∈ Ioo (0:ℝ) (1/2)) (hb : β ∈ Ioo (0:ℝ) (1/2))
    (hab : α < β) : 0 < scale α β := by
  have h := parameter_pos ha
  have k := parameter_pos hb
  have j := sub_pos.mpr (strict_param ha.1 hab)
  have e : 0 < 1-2*β := by linarith [hb.2]
  unfold scale
  positivity

theorem change_limit (ha : α ∈ Ioo (0:ℝ) (1/2)) (hb : β ∈ Ioo (0:ℝ) (1/2))
    (hz : densityE α = 0) :
    Tendsto (change α β) atTop (𝓝 (scale α β * densityE β)) := by
  have h := ((((value_limit ha).mul (loss_limit hb)).sub
    ((value_limit hb).mul (loss_limit ha))).const_mul (parameter α * parameter β)).div_const
    (parameter α - parameter β)
  have e : limitLoss α = 0 := by rw [limitLoss,hz];ring
  rw [e,limitLoss_eq hb] at h
  convert h using 2 <;> try rfl
  unfold scale
  rw [div_mul_eq_div_div]
  ring

theorem recover (ha : α ∈ Ioo (0:ℝ) (1/2)) (hb : β ∈ Ioo (0:ℝ) (1/2))
    (hab : α < β) (hz : densityE α = 0)
    {u v : (n : ℕ) → Vec n} (hu : ∀ n, Mode α (u n)) (hv : ∀ n, Mode β (v n)) :
    Tendsto (fun n => pair (u n) (v n) - mean (u n) * mean (v n)) atTop
      (𝓝 (scale α β * densityE β)) := by
  apply Tendsto.congr' _ (change_limit ha hb hz)
  filter_upwards with n
  exact (excess_eq ha hb hab (hu n) (hv n)).symm

def Small (α β : ℝ) : Prop := ∀ ε > (0:ℝ), ∃ᶠ n in atTop,
  ∃ u v : Vec n, Mode α u ∧ Mode β v ∧ pair u v ≤ mean u * mean v + ε

theorem large (ha : α ∈ Ioo (0:ℝ) (1/2)) (hb : β ∈ Ioo (0:ℝ) (1/2))
    (hab : α < β) (hz : densityE α = 0) (h : 0 < densityE β) :
    ∃ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ u v : Vec n, Mode α u → Mode β v →
      mean u * mean v + ε < pair u v := by
  have hp := mul_pos (scale_pos ha hb hab) h
  refine ⟨_,half_pos hp,?_⟩
  filter_upwards [(tendsto_order.mp (change_limit ha hb hz)).1 _
    (half_lt_self hp)] with n hn u v hu hv
  rw [← excess_eq ha hb hab hu hv,excess] at hn
  linarith only [hn]

theorem small_iff (ha : α ∈ Ioo (0:ℝ) (1/2)) (hb : β ∈ Ioo (0:ℝ) (1/2))
    (hab : α < β) (hz : densityE α = 0) : Small α β ↔ densityE β = 0 := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨ε,hε,he⟩ := large ha hb hab hz
      ((density_nonneg (Ioo_subset_Icc_self hb)).lt_of_ne (Ne.symm hne))
    obtain ⟨n,⟨u,v,hu,hv,hp⟩,he'⟩ := ((h ε hε).and_eventually he).exists
    exact hp.not_gt (he' u v hu hv)
  · intro he ε hε
    have h := change_limit ha hb hz
    rw [he,mul_zero] at h
    apply Eventually.frequently
    filter_upwards [(tendsto_order.mp h).2 _ hε] with n hn
    obtain ⟨u,hu⟩ := mode_exists ha n
    obtain ⟨v,hv⟩ := mode_exists hb n
    refine ⟨u,v,hu,hv,?_⟩
    rw [← excess_eq ha hb hab hu hv,excess] at hn
    linarith only [hn]

end
end Theory.KitaevPauli.Ring.Reset
