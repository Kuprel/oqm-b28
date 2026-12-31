import HarnackGrowth
import PropagationNear

/-!
# Comparing two unweighted overlaps

Pointwise order at the first site would suffice. An equivalent
condition compares partial sums at two possibly different sites.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Theory.KitaevCut.Harnack
open Matrix Join Set Splice Boundary Propagation
open scoped Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}
open Filter KitaevLimit Descent _root_.Theory.KitaevCut.Localization

def partialSum (t : ℝ) (i M : ℕ) := ∑ n ∈ Finset.range M, affinity t n i ^ 2

theorem sums_bounded (ht : 0 < t) (hz : bulk t = 0) (i : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m, partialSum t i m ≤ C := by
  have h := (at_fixed_site ht i).mp hz
  exact ⟨_,tsum_nonneg (fun n => sq_nonneg (affinity t n i)),
    fun m => h.sum_le_tsum (Finset.range m) (fun n _ => sq_nonneg _)⟩

theorem compare_partial (ha : 0 < a) (hb : 0 < b) (hz : bulk b = 0)
    (hK : 0 ≤ K) (h : ∀ M : ℕ, ∃ m ≥ M, partialSum a i m ≤ c+K*partialSum b j m) :
    bulk a = 0 := by
  obtain ⟨C,_,hc⟩ := sums_bounded hb hz j
  apply (at_fixed_site ha i).mpr
  refine summable_of_sum_range_le (c := c+K*C) (fun n => sq_nonneg _) ?_
  intro M
  obtain ⟨m,hm,he⟩ := h M
  have l : partialSum a i M ≤ partialSum a i m :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm) (fun n _ _ => sq_nonneg _)
  exact l.trans (he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hc m) hK)))

theorem compare_subsequence (ha : 0 < a) (hb : 0 < b) (hz : bulk b = 0)
    {f : ℕ → ℕ} (hf : Function.Injective f)
    (h : ∀ᶠ n : ℕ in atTop, affinity a n i ^ 2 ≤ K * affinity b (f n) j ^ 2) :
    bulk a = 0 := by
  apply (at_fixed_site ha i).mpr
  apply Summable.of_norm_bounded_eventually ((((at_fixed_site hb j).mp hz).comp_injective hf).mul_left K)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [h] with n hn
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact hn

theorem return_pair
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
    (h : ¬ ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0)
    (hd : 0 < d) :
    ∃ a b : ℝ, rootLimit < a ∧ a < b ∧ b ≤ lastLimit ∧ b-a < d ∧ bulk a ≠ 0 ∧ bulk b = 0 := by
  obtain ⟨t,ht,k⟩ := positive_interior hp h
  obtain ⟨a,b,ha,hab,hb,hg,he,hz⟩ := near_zero ht.1 ht.2 k hd
  have hx := rootLimit_mem.1.trans_lt (ht.1.trans_le ha)
  exact ⟨a,b,ht.1.trans_le ha,hab,hb,hg,fun q => he.ne' ((limit_zero_iff hx).mpr q),
    (limit_zero_iff (hx.trans hab)).mp hz⟩

theorem single_iff_partial
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
    (hd : 0 < d) :
    (∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) ↔
      ∀ a b : ℝ, rootLimit < a → a < b → b ≤ lastLimit → b-a < d →
        ∃ (i j : ℕ) (c K : ℝ), 0 ≤ K ∧ ∀ M : ℕ, ∃ m ≥ M,
          partialSum a i m ≤ c+K*partialSum b j m := by
  constructor
  · intro h a b ha hab hb _
    have ht := rootLimit_mem.1.trans_lt ha
    have hz := (limit_zero_iff ht).mp (limit_interior hp h ht (hab.le.trans hb))
    obtain ⟨c,_,hc⟩ := sums_bounded ht hz 0
    exact ⟨0,0,c,0,le_rfl,fun M => ⟨M,le_rfl,by simpa only [zero_mul,add_zero] using hc M⟩⟩
  · intro h
    by_contra fail
    obtain ⟨a,b,ha,hab,hb,hg,he,hz⟩ := return_pair hp fail hd
    obtain ⟨i,j,c,K,hK,hc⟩ := h a b ha hab hb hg
    have ht := rootLimit_mem.1.trans_lt ha
    exact he (compare_partial ht (ht.trans hab) hz hK hc)

theorem single_of_subsequence
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
    (hd : 0 < d)
    (h : ∀ a b : ℝ, rootLimit < a → a < b → b ≤ lastLimit → b-a < d →
      ∃ (i j : ℕ) (K : ℝ) (f : ℕ → ℕ), Function.Injective f ∧
        ∀ᶠ n : ℕ in atTop, affinity a n i ^ 2 ≤ K * affinity b (f n) j ^ 2) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  by_contra fail
  obtain ⟨a,b,ha,hab,hb,hg,he,hz⟩ := return_pair hp fail hd
  obtain ⟨i,j,K,f,hf,hc⟩ := h a b ha hab hb hg
  have ht := rootLimit_mem.1.trans_lt ha
  exact he (compare_subsequence ht (ht.trans hab) hz hf hc)

theorem single_of_first
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
    (hd : 0 < d)
    (h : ∀ a b : ℝ, rootLimit < a → a < b → b ≤ lastLimit → b-a < d →
      ∀ᶠ n : ℕ in atTop, affinity a n 0 ≤ affinity b n 0) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  apply single_of_subsequence hp hd
  intro a b ha hab hb hg
  refine ⟨0,0,1,id,Function.injective_id,?_⟩
  filter_upwards [h a b ha hab hb hg] with n hn
  rw [one_mul,id_eq]
  exact pow_le_pow_left₀ (affinity_pos (rootLimit_mem.1.trans_lt ha) n 0).le hn 2

end
end Theory.KitaevCut.Harnack
