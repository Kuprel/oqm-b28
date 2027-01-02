import ArmMapObstruction

/-! A countable family of finite problems equivalent to absence of re-entry. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Theory.KitaevCut.ArmMap
open ArmDrop Matrix Filter Set Join KitaevLimit Splice Theory.KitaevCut.Localization
open scoped Topology Real
noncomputable section

variable {n : ℕ} {t a r s p x y K c b : ℝ} {u v : Cube n → ℝ}
variable {H R : ℝ}

variable {m : ℕ} {w : Cube m → ℝ}
theorem down (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
    (h : ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0)
    (ha : 0 < a) (hab : a ≤ b) (hz : bulk b = 0) : bulk a = 0 := by
  apply h
  rw [first_zero_eq hp]
  exact ⟨one_div_le_one_div_of_le (by positivity)
    (add_le_add_right (hab.trans (le_lastLimit_of_zero (ha.trans_le hab) hz)) _),
    one_div_le_one_div_of_le (by norm_num) (le_add_of_nonneg_right ha.le)⟩

theorem full (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
    (h : ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0)
    (ha : a ∈ band) (x : ℝ) (n : ℕ) : Covered a (edge a x) 1 n := by
  have ha' : 0 < a := lt_trans (by norm_num) ha.1
  exact make_cover n ha' ((min_le_right _ _).trans_lt (by norm_num : (87/500:ℝ) < 1))
    (fun _ hb => down hp h ha' hb.1)

theorem countable (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
    {δ : ℚ} (hδ : 0 < δ) :
    (∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) ↔
      ∀ q : ℚ, (q:ℝ) ∈ band → ∀ n, Covered q (edge q δ) 1 n := by
  refine ⟨fun h _ ha n => full hp h ha _ n,fun h => ?_⟩
  by_contra hf
  obtain ⟨q,hq,b,hb,hh,hz,_⟩ := failure hp hf (x := δ) (by exact_mod_cast hδ)
  have ha : 0 < (q:ℝ) := lt_trans (by norm_num) hq.1
  exact hh.ne' (necessity ha (ha.trans hb.1) hz (K := 1)
    fun N => ⟨N,le_rfl,(h q hq N).at_point (Ioo_subset_Icc_self hb)⟩)

theorem sparse (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
    (hx : 0 < x) :
    (∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) ↔
      ∀ q : ℚ, (q:ℝ) ∈ band → ∀ b ∈ Ioo (q:ℝ) (edge q x),
        ∀ c : ℝ, 0 < c → ∀ N : ℕ, ∃ n ≥ N, ∃ m,
          Upper q b (c * √(ArmDrop.weight n)) n m := by
  constructor
  · intro h q hq b hb c hc N
    have ha : 0 < (q:ℝ) := lt_trans (by norm_num) hq.1
    have hb' : 0 < b := ha.trans hb.1
    obtain ⟨n,hn,hk⟩ := ((eventually_ge_atTop N).and (diverges hc 1)).exists
    obtain ⟨m,hm⟩ := (full hp h hq x n).at_point (Ioo_subset_Icc_self hb)
    obtain ⟨u,s,hu⟩ := exists_arm ha n
    obtain ⟨w,r,hw⟩ := exists_good (site hb' m).dsym (site hb' m).neg (site hb' m).conn
    exact ⟨n,hn,m,(upper_iff ha hb' hu hw).mpr
      (((upper_iff ha hb' hu hw).mp hm).imp_left (fun hs => hs.trans hk))⟩
  · intro h
    by_contra hf
    obtain ⟨q,hq,b,hb,_,_,c,hc,he⟩ := failure hp hf hx
    obtain ⟨N,hN⟩ := eventually_atTop.1 he
    obtain ⟨n,hn,m,hm⟩ := h q hq b hb c hc N
    exact (lt_irrefl _) (hN n hn m _ hm)

end
end Theory.KitaevCut.ArmMap
