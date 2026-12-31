import ProbeRows
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The total length of the passing cells
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Probe
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Real PathGap Central Frontier Filter
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p q K x y z ε α β : ℝ}

open MeasureTheory

def widthHalf (m : ℕ) : ℝ := 1/(48*m)

def bin (m j : ℕ) := Ioc (sample m j - widthHalf m) (sample m j + widthHalf m)

def good (m : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (m+1)).filter (PassAt m)

theorem in_good : j ∈ good m ↔ j ≤ m ∧ PassAt m j := by
  classical
  simp [good]

def unionCells (m : ℕ) : Set ℝ := ⋃ j ∈ good m, bin m j

theorem union_iff : α ∈ unionCells m ↔ ∃ j ∈ good m, α ∈ bin m j := by
  simp [unionCells]

theorem union_measurable (m : ℕ) : MeasurableSet (unionCells m) :=
  MeasurableSet.biUnion (good m).countable_toSet (fun _ _ => measurableSet_Ioc)

theorem halves_pos (hm : 0 < m) : 0 < widthHalf m := by unfold widthHalf; positivity

theorem sample_step (m j : ℕ) :
    sample m (j+1) + widthHalf m = sample m j - widthHalf m := by
  rw [sample,sample,widthHalf,Nat.cast_add,Nat.cast_one]
  by_cases h : m = 0
  · simp [h]
  field_simp
  ring

theorem ordered_bins (hm : 0 < m) (hij : i < j) : Disjoint (bin m j) (bin m i) := by
  apply Ioc_disjoint_Ioc_of_le
  rw [← sample_step]
  exact add_le_add_left ((sample_anti hm).antitone (Nat.succ_le_of_lt hij)) _

theorem bins_disjoint (hm : 0 < m) : (↑(good m) : Set ℕ).PairwiseDisjoint (bin m) := by
  intro i _ j _ h
  rcases lt_or_gt_of_ne h with h|h
  · exact (ordered_bins hm h).symm
  · exact ordered_bins hm h

theorem bin_length (hm : 0 < m) (j : ℕ) :
    volume.real (bin m j) = 1/(24*m) := by
  rw [bin,Real.volume_real_Ioc,max_eq_left (by linarith [halves_pos hm])]
  rw [widthHalf]
  field_simp
  ring

theorem union_length (hm : 0 < m) :
    volume.real (unionCells m) = (good m).card/(24*(m:ℝ)) := by
  rw [unionCells,measureReal_biUnion_finset (bins_disjoint hm) (fun _ _ => measurableSet_Ioc)
    (fun j _ => by rw [bin];finiteness)]
  simp only [bin_length hm,Finset.sum_const,nsmul_eq_mul]
  ring

end
end Theory.KitaevPauli.Ring.Probe
