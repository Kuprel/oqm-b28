import MovingUniform

/-!
# A fixed interval with a uniform threshold on walk lengths
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Moving
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding PairDecay Saddle Band
open scoped Real
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y w d M θ : ℝ} {l : ℕ}
variable {T : ℕ → ℝ} {L : ℕ → ℕ}

open Cluster

theorem forced_profile (hs : Stretch y r) (ha : a < Zoom.rate r) (hb : Zoom.rate r < b) (l : ℕ) :
    ∃ u v : ℝ, 0 < u ∧ u < v ∧ v < 1 ∧
      ∀ᶠ n in atTop, ∀ f ∈ Ioo u v, Fraction.Fails n l a b f ∧ (l:ℝ)+1 ≤ profile n f := by
  have hy := rootLimit_mem.1.trans_lt hs.1
  have hr := hy.trans hs.2.1
  have hr₁ : r ≤ 1 := hs.2.2.1.trans ((lastLimit_lt 0).le.trans
    (root_bounds (lastRoot_greatest 0).1.1 (lastRoot_greatest 0).1.2).2)
  have hz := hs.2.2.2.1
  obtain ⟨w,hw,hw',hww⟩ := Cluster.window hr hz ha hb
  have hx : max y w < r := max_lt hs.2.1 hw'
  obtain ⟨p,q,hp,hpq,hq,he⟩ := Fraction.force (hy.trans_le (le_max_left _ _)) hx hr₁
    (hs.2.2.2.2 _ ⟨le_max_left _ _,hx⟩) hz (by positivity : 0 ≤ (l:ℝ)+1)
  have hwp := (le_max_right _ _).trans_lt hp
  have hp₀ := hw.trans hwp
  obtain ⟨u,v,hu,huv,hv,h⟩ := Fraction.spread hp₀ hpq (hq.trans_le hr₁)
  refine ⟨u,v,hu,huv,hv,?_⟩
  filter_upwards [hww,he,h,eventually_gt_atTop 0] with n hwk he' hn hn₀ f hf
  have hc : ContinuousOn (density n) (Icc p q) :=
    fun t ht => (density_cont hn₀ (hp₀.trans_le ht.1)).continuousWithinAt
  obtain ⟨t,ht,rfl⟩ :=
    intermediate_value_Icc hpq.le hc (show f ∈ Icc (density n p) (density n q) from
      ⟨(hn.1.trans hf.1).le,(hf.2.trans hn.2).le⟩)
  have ht₀ := hp₀.trans_le ht.1
  constructor
  · refine Fraction.at_fraction hn₀ ht₀ (he' t ht) ?_
    filter_upwards [hwk] with k hk using hk t ⟨hwp.le.trans ht.1,ht.2.trans hq.le⟩
  rw [profile_eq hn₀ ht₀]
  exact le_of_tendsto_of_tendsto tendsto_const_nhds
    (excess_limit hn₀ ht₀ (mode_good ht₀ n)) ((he' t ht).mono fun _ hk => hk.le)

/-- The interval is fixed before the cut size. At each sufficiently large cut, the
threshold on walk length is independent of the mark fraction in this interval. -/
theorem forced (hs : Stretch y r) (ha : a < Zoom.rate r) (hb : Zoom.rate r < b) (l : ℕ) :
    ∃ u v : ℝ, 0 < u ∧ u < v ∧ v < 1 ∧
      ∀ᶠ n in atTop, ∀ᶠ k in atTop, ∀ i, Inside k i u v → Loss n k l i ∧ Inside k i a b := by
  obtain ⟨u,v,hu,huv,hv,h⟩ := forced_profile hs ha hb l
  obtain ⟨c,hc,hc'⟩ := exists_between huv
  obtain ⟨d,hcd,hd⟩ := exists_between hc'
  have he : Icc c d ⊆ Ioo u v := fun _ hz => ⟨hc.trans_le hz.1,hz.2.trans_lt hd⟩
  have he' : Icc c d ⊆ Ioo (0:ℝ) 1 :=
    fun _ hz => ⟨hu.trans (he hz).1,(he hz).2.trans hv⟩
  refine ⟨c,d,hu.trans hc,hcd,hd.trans hv,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with n hn hn'
  have h₀ := all_indices (l:=l) hn' isCompact_Icc he' (fun _ hx => (hn _ (he hx)).2)
  filter_upwards [h₀] with k hk i hi
  have hkp := inside_pos hi
  have hi' : portion k i ∈ Icc c d := Ioo_subset_Icc_self ((inside_div hkp).mp hi)
  exact ⟨hk _ hi',(Fraction.rational hkp (hn _ (he hi')).1).1⟩

end
end Theory.KitaevCut.Moving
