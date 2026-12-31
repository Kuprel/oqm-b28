import ProbeCover

/-!
# Counting passing samples gives the measure of the zero set
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Probe
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Real PathGap Central Frontier Filter
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p q K x y z ε α β : ℝ}

open MeasureTheory

theorem zeroWindow_subset : zeroWindow ⊆ Icc (0:ℝ) (1/2) := fun _ h => window_mem h.1

theorem zeroWindow_closed : IsClosed zeroWindow := by
  let I := Icc (11/24:ℝ) (1/2)
  have hi : I ⊆ Icc (0:ℝ) (1/2) := fun _ h => window_mem h
  have hc : ContinuousOn densityE I := KitaevLimit.density_continuous.mono hi
  exact isClosed_Icc.isClosed_eq hc (continuousOn_const (c := (0:ℝ)))

theorem measure_limit : Tendsto (fun m => volume (unionCells m)) atTop
    (nhds (volume zeroWindow)) :=
  tendsto_measure_of_tendsto_indicator atTop union_measurable
    (measurableSet_Icc (a := (0:ℝ)) (b := 1)) (by finiteness)
    ((eventually_gt_atTop (0:ℕ)).mono fun _ h => union_subset h) in_limit

theorem good_limit : Tendsto (fun m => (good m).card/(24*(m:ℝ))) atTop
    (nhds (volume.real zeroWindow)) := by
  have hf : volume zeroWindow ≠ ⊤ := ne_top_of_le_ne_top
    (by finiteness : volume (Icc (0:ℝ) (1/2)) ≠ ⊤) (measure_mono zeroWindow_subset)
  have ht := (ENNReal.tendsto_toReal hf).comp measure_limit
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  exact union_length hm

theorem outer_length (hm : 0 < m) :
    volume.real zeroWindow ≤ (good m).card/(24*(m:ℝ)) := by
  rw [← union_length hm]
  refine measureReal_mono ?_ (ne_top_of_le_ne_top
    (by finiteness : volume (Icc (0:ℝ) 1) ≠ ⊤) (measure_mono (union_subset hm)))
  exact fun α h => (union_window h.1 hm).mpr (all_rows h.1 h.2 hm)

end
end Theory.KitaevPauli.Ring.Probe
