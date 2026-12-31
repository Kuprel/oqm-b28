import MeshFirst

/-!
# Bounding a gap in the passing samples by the number of omissions
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Probe.Mesh
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Real PathGap Central Frontier Filter KitaevBlock.Tilt
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p q K x y z ε α β : ℝ}

def leftOf (m i : ℕ) := (good m).filter (· ≤ i)
def rightOf (m i : ℕ) := (good m).filter (i ≤ ·)

theorem brackets (hi : i ≤ extent m) :
    ∃ j ∈ good m, ∃ k ∈ good m, j ≤ i ∧ i ≤ k ∧
      ∀ l, j < l → l < k → l ∉ good m := by
  have hl : (leftOf m i).Nonempty := ⟨0,Finset.mem_filter.mpr ⟨zeroth m,Nat.zero_le _⟩⟩
  have hr : (rightOf m i).Nonempty :=
    ⟨extent m,Finset.mem_filter.mpr ⟨extent_good m,hi⟩⟩
  have hj := Finset.mem_filter.mp (Finset.max'_mem (leftOf m i) hl)
  have hk := Finset.mem_filter.mp (Finset.min'_mem (rightOf m i) hr)
  refine ⟨_,hj.1,_,hk.1,hj.2,hk.2,?_⟩
  intro l hl' hr' hh
  rcases le_total l i with h|h
  · exact hl'.not_ge (Finset.le_max' (leftOf m i) l (Finset.mem_filter.mpr ⟨hh,h⟩))
  · exact hr'.not_ge (Finset.min'_le (rightOf m i) l (Finset.mem_filter.mpr ⟨hh,h⟩))

theorem gap_bound (hk : k ∈ good m) (hc : ∀ l, j < l → l < k → l ∉ good m) :
    k ≤ j + missing m + 1 := by
  have ht : Finset.Ioo j k ⊆ Finset.range (extent m + 1) \ good m := by
    intro l h
    have hh := Finset.mem_Ioo.mp h
    have hu := le_extent hk
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega),hc l hh.1 hh.2⟩
  have h := Finset.card_le_card ht
  rw [← missing_count,Nat.card_Ioo] at h
  omega

theorem short_gap (hi : i ≤ extent m) :
    ∃ j ∈ good m, ∃ k ∈ good m, j ≤ i ∧ i ≤ k ∧ k ≤ j + missing m + 1 := by
  obtain ⟨j,hj,k,hk,hl,hr,h⟩ := brackets hi
  exact ⟨j,hj,k,hk,hl,hr,gap_bound hk h⟩

theorem closest_before (hp : FirstZero p) (hl : 11/24 ≤ p) (hm : 0 < m) (ha : p ≤ α) :
    closest m α ≤ extent m := by
  have ht : closest m p ∈ good m := in_good.mpr
    ⟨closest_le hl m,all_rows ⟨hl,hp.1.1.2⟩ hp.1.2 hm⟩
  exact (closest_anti m ha).trans (le_extent ht)

end
end Theory.KitaevPauli.Ring.Probe.Mesh
