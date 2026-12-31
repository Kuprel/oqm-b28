import ProbeExtent

/-!
# The number of failures before the last pass measures all returns to positive density
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Probe
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Real PathGap Central Frontier Filter
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p q K x y z ε α β : ℝ}

open MeasureTheory

def missing (m : ℕ) : ℕ := extent m + 1 - (good m).card

def returns (p : ℝ) : Set ℝ := Icc p (1/2:ℝ) \ zeroWindow

theorem good_range (m : ℕ) : good m ⊆ Finset.range (extent m+1) :=
  fun _ h => Finset.mem_range.mpr (Nat.lt_succ_of_le (le_extent h))

theorem missing_count (m : ℕ) :
    missing m = ((Finset.range (extent m+1)) \ good m).card := by
  rw [Finset.card_sdiff_of_subset (good_range m),Finset.card_range,missing]

theorem missed_iff : i ∈ (Finset.range (extent m+1)) \ good m ↔
    ¬ PassAt m i ∧ ∃ j, i < j ∧ j ≤ m ∧ PassAt m j := by
  rw [Finset.mem_sdiff,Finset.mem_range,Nat.lt_succ_iff,in_good]
  constructor
  · rintro ⟨hi,hf⟩
    have h0 := in_good.mp (extent_good m)
    have hh : ¬ PassAt m i := fun h => hf ⟨hi.trans h0.1,h⟩
    exact ⟨hh,_,hi.lt_of_ne (fun he => hh (he.symm ▸ h0.2)),h0⟩
  · rintro ⟨h,i',hi,hj,hp⟩
    exact ⟨hi.le.trans (le_extent (in_good.mpr ⟨hj,hp⟩)),fun hh => h hh.2⟩

theorem missing_id (m : ℕ) : (missing m:ℝ)/(24*(m:ℝ)) =
    ((extent m+1:ℕ):ℝ)/(24*(m:ℝ)) - (good m).card/(24*(m:ℝ)) := by
  have hh := Finset.card_le_card (good_range m)
  rw [Finset.card_range] at hh
  rw [missing,Nat.cast_sub hh,sub_div]

theorem subset_from_first (hp : FirstZero p) :
    zeroWindow ⊆ Icc p (1/2:ℝ) :=
  fun _ h => ⟨hp.2 ⟨window_mem h.1,h.2⟩,h.1.2⟩

theorem return_length (hp : FirstZero p) :
    volume.real (returns p) = (1/2-p) - volume.real zeroWindow := by
  rw [returns,measureReal_sdiff (subset_from_first hp) zeroWindow_closed.measurableSet,
      Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hp.1.1.2)]

theorem missing_limit (hp : FirstZero p) (hl : 11/24 ≤ p) :
    Tendsto (fun m => (missing m:ℝ)/(24*(m:ℝ))) atTop (nhds (volume.real (returns p))) := by
  rw [return_length hp]
  exact ((extent_limit hp hl).sub good_limit).congr'
    (Eventually.of_forall fun m => (missing_id m).symm)

end
end Theory.KitaevPauli.Ring.Probe
