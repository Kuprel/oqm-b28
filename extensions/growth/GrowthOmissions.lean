import GrowthGrid

/-!
# A run forces a positive fraction of missing samples
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Growth
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Real PathGap Central Frontier Probe Filter
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N d : ℕ} {a b r s t c p q K x y z ε α β : ℝ}

theorem Run.many (h : Run m d i) (hd : 0 < d) : m < d * missing m := by
  have hs : Finset.Icc i (i+m/d) ⊆ (Finset.range (extent m+1)) \ good m := by
    intro j hj
    obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp hj
    exact missed_iff.mpr ⟨h.2.2.2 _ ha hb,_,hb.trans_lt h.2.1,
      extent_le m,(in_good.mp (extent_good m)).2⟩
  have hh := Finset.card_le_card hs
  rw [Nat.card_Icc,← missing_count] at hh
  have hl : m/d < missing m := by omega
  rw [mul_comm]
  exact (Nat.div_lt_iff_lt_mul hd).mp hl

theorem runs (hd : 4 ≤ d) (hm : 8*d ≤ m) (h : ¬ Calm m d) :
    ∃ i, Run m d i := by
  rw [Calm] at h
  push Not at h
  obtain ⟨i,hi,hb,hv⟩ := h
  exact ⟨i,run_of_violation hd hm hi hb hv⟩

theorem few_calm (hd : 4 ≤ d) (hm : 8*d ≤ m) (h : d * missing m ≤ m) :
    Calm m d := by
  by_contra hv
  obtain ⟨_,ht⟩ := runs hd hm hv
  exact (ht.many (by omega)).not_ge h

theorem eventually_calm (hp : FirstZero p) (hl : 11/24 ≤ p) (h : PathGap.Interval p)
    (hd : 4 ≤ d) :
    ∃ M, ∀ m ≥ M, Calm m d ∧ ∀ i, ¬ Run m d i := by
  obtain ⟨K,hK⟩ := eventually_few hp hl h d (by omega)
  refine ⟨max K (8*d),fun m hm => ?_⟩
  have hf := hK m (by omega)
  exact ⟨few_calm hd (by omega) hf.le,fun i hr => (hr.many (by omega)).not_ge hf.le⟩

end
end Theory.KitaevPauli.Ring.Growth
