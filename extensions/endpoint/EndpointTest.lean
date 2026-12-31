import EndpointSingle

/-!
# A test for zero density using the fraction of paths with single endpoints
-/

set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace Theory.KitaevPauli.Ring.Endpoint
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

def Long (n k : ℕ) := (n+3)^2 ≤ 2*k

theorem low_score (ha : α ∈ Ioo (0:ℝ) (1/2)) (hz : densityE α = 0)
    (hk : Long n k) : score α n (2*k) ≤ 5 := by
  have h := (abs_le.mp (ring_error (Ioo_subset_Icc_self ha) n)).2
  rw [hz,mul_zero,sub_zero] at h
  have hs : Real.sqrt 2 ≤ 3/2 := by norm_num [Real.sqrt_le_iff]
  linarith only [(score_bounds ha hk).2,h,mul_le_mul hs ha.2.le ha.1.le (by norm_num : (0:ℝ) ≤ 3/2)]

theorem zero_of_bounded (ha : α ∈ Ioo (0:ℝ) (1/2)) {C : ℝ}
    (h : ∀ m, ∃ n ≥ m, ∃ k, Long n k ∧ score α n (2*k) ≤ C) : densityE α = 0 := by
  apply le_antisymm _ (density_nonneg (Ioo_subset_Icc_self ha))
  by_contra! he
  obtain ⟨m,hm⟩ := exists_nat_gt ((C/2 + Real.sqrt 2*α)/densityE α)
  obtain ⟨n,hn,k,hk,hc⟩ := h m
  have ht : (m:ℝ) ≤ ((n+3:ℕ):ℝ) := by exact_mod_cast hn.trans (by omega : n ≤ n+3)
  have hl := (div_lt_iff₀ he).mp (hm.trans_le ht)
  have h1 := (abs_le.mp (ring_error (Ioo_subset_Icc_self ha) n)).1
  linarith only [hl,h1,hc,(score_bounds ha hk).1]

theorem zero_iff_often_low (ha : α ∈ Ioo (0:ℝ) (1/2)) :
    densityE α = 0 ↔ ∀ m, ∃ n ≥ m, ∃ k, Long n k ∧ score α n (2*k) ≤ 5 := by
  refine ⟨fun hz m => ?_,zero_of_bounded ha⟩
  have hk : Long m ((m+3)^2) := by unfold Long; omega
  exact ⟨m,le_rfl,_,hk,low_score ha hz hk⟩

theorem zero_iff_low (ha : α ∈ Ioo (0:ℝ) (1/2)) :
    densityE α = 0 ↔ ∀ n k, Long n k → score α n (2*k) ≤ 5 := by
  refine ⟨fun hz _ _ hk => low_score ha hz hk,fun h => (zero_iff_often_low ha).mpr ?_⟩
  intro m
  have hk : Long m ((m+3)^2) := by unfold Long; omega
  exact ⟨m,le_rfl,_,hk,h _ _ hk⟩

theorem Ordered.score_le (h : Ordered n k) (ha : α ∈ Ioo (0:ℝ) (1/2))
    (hb : β ∈ Ioo (0:ℝ) (1/2)) (hab : α < β) : score β n k ≤ score α n k := by
  rw [score_eq ha,score_eq hb]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (h.gain_le ha hb hab) _) (sites_pos n).le

def OneTest : Prop := ∀ m : ℕ, ∃ n ≥ m, ∃ k, Long n k ∧ Ordered n (2*k)

theorem single_of_one_test (h : OneTest)
    (hp : IsLeast {a : ℝ | a ∈ Icc (0:ℝ) (1/2) ∧ densityE a = 0} p) (hpos : 0 < p) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  intro a ha
  rcases ha.1.eq_or_lt with e|hlt
  · exact e ▸ hp.1.2
  rcases ha.2.eq_or_lt with e|hr
  · rw [e]; exact density_half
  have h1 : p ∈ Ioo (0:ℝ) (1/2) := ⟨hpos,hlt.trans hr⟩
  have h2 : a ∈ Ioo (0:ℝ) (1/2) := ⟨hpos.trans hlt,hr⟩
  apply (zero_iff_often_low h2).mpr
  intro m
  obtain ⟨n,hn,k,hk,ho⟩ := h m
  exact ⟨n,hn,k,hk,(ho.score_le h1 h2 hlt).trans (low_score h1 hp.1.2 hk)⟩

end
end Theory.KitaevPauli.Ring.Endpoint
