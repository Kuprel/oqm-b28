import ArmMapRank

/-! Exact signed alternatives at two different couplings. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Theory.KitaevCut.ArmMap
open ArmDrop Matrix Filter Set Join KitaevLimit Splice Theory.KitaevCut.Localization
open scoped Topology Real
noncomputable section

variable {n : ℕ} {t a r s p x y K c b : ℝ} {u v : Cube n → ℝ}
variable {H R : ℝ}

variable {m : ℕ} {w : Cube m → ℝ}
theorem right_positive (hb : 0 < b) (hb' : b < 1) (hn : bulk b ≠ 0) :
    ∀ᶠ m in atTop, ∃ w r, Good (D b m) w r ∧ 0 < r := by
  have h := mt (zero_iff_negative hb hb').mpr hn
  obtain ⟨m,hm⟩ := not_forall.mp h
  have ex (k : ℕ) := exists_good (site hb k).dsym (site hb k).neg (site hb k).conn
  choose v d hv using ex
  have mono := signed_strictMono hb (s := d) fun k => ⟨v k,hv k⟩
  have hd : 0 ≤ d m := le_of_not_gt fun hh => hm ⟨v m,d m,hv m,hh⟩
  filter_upwards [eventually_gt_atTop m] with k hk
  exact ⟨v k,d k,hv k,hd.trans_lt (mono hk)⟩

theorem provide (ha : 0 < a) (hb : 0 < b) (hb' : b < 1)
    (h : bulk b = 0 → bulk a = 0) :
    ∀ᶠ m in atTop, ∀ n, ∃ Z W : Rect n m, Solid a b 1 Z W := by
  by_cases hz : bulk b = 0
  · exact Eventually.of_forall fun m n => by
      obtain ⟨w,r,hw,_⟩ := negative_of_zero hb hz m
      obtain ⟨u,s,hu⟩ := exists_arm ha n
      exact rank ha hb hu hw (.inl (by nlinarith [Splice.strict ha (h hz) hu]))
  · filter_upwards [right_positive hb hb' hz] with m hm
    intro n
    obtain ⟨w,r,hw,hr⟩ := hm
    obtain ⟨u,s,hu⟩ := exists_arm ha n
    exact rank ha hb hu hw (.inr hr)

theorem necessity (ha : 0 < a) (hb : 0 < b) (hz : bulk b = 0)
    (h : ∀ N : ℕ, ∃ n ≥ N, ∃ m, Upper a b K n m) : bulk a = 0 := by
  refine bounded_forces_zero ha (K^2) (fun N => ?_)
  obtain ⟨n,hn,m,hm⟩ := h N
  obtain ⟨u,s,hu⟩ := exists_arm ha n
  obtain ⟨w,r,hw,hr⟩ := negative_of_zero hb hz m
  have hk := bound ha hb hu hw hm hr.le
  exact ⟨n,hn,u,hu.unit,by
    rw [arm_value hu]
    exact pow_le_pow_left₀ (ha.le.trans (signed_lower ha hu)) hk 2⟩

theorem exact_test (ha : 0 < a) (hb : 0 < b) (hb' : b < 1) :
    (bulk b = 0 → bulk a = 0) ↔
      ∃ K : ℝ, ∀ N : ℕ, ∃ n ≥ N, ∃ m, Upper a b K n m := by
  refine ⟨fun h => ⟨1,fun N => ?_⟩,?_⟩
  · obtain ⟨m,hm⟩ := (provide ha hb hb' h).exists
    obtain ⟨_,_,hp⟩ := hm N
    exact ⟨N,le_rfl,m,hp.upper⟩
  · rintro ⟨K,h⟩ hz
    exact necessity ha hb hz h

end
end Theory.KitaevCut.ArmMap
