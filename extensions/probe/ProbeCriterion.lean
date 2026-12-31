import ProbeOmitted

/-!
# A single transition is equivalent to a vanishing fraction of omitted samples
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Probe
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Real PathGap Central Frontier Filter
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p q K x y z ε α β : ℝ}

open MeasureTheory

theorem returns_measurable (p : ℝ) : MeasurableSet (returns p) :=
  measurableSet_Icc.diff zeroWindow_closed.measurableSet

theorem returns_finite (p : ℝ) : volume (returns p) ≠ ⊤ :=
  ne_top_of_le_ne_top (by finiteness : volume (Icc p (1/2:ℝ)) ≠ ⊤)
    (measure_mono (show returns p ⊆ Icc p (1/2:ℝ) from fun _ h => h.1))

theorem return_positive (hp : FirstZero p) (h : ¬ Interval p) :
    0 < volume.real (returns p) := by
  unfold PathGap.Interval at h
  push Not at h
  obtain ⟨x,hx,hn⟩ := h
  have hx0 : p < x := hx.1.lt_of_ne (fun he => hn (he ▸ hp.1.2))
  have hx1 : x < 1/2 := hx.2.lt_of_ne (fun he => hn (he.symm ▸ density_half))
  have hu : IsOpen (Ioo p (1/2:ℝ) ∩ zeroWindowᶜ) :=
    isOpen_Ioo.inter zeroWindow_closed.isOpen_compl
  have hi : x ∈ Ioo p (1/2:ℝ) ∩ zeroWindowᶜ := ⟨⟨hx0,hx1⟩,fun h => hn h.2⟩
  obtain ⟨δ,hδ,hh⟩ := Metric.isOpen_iff.mp hu x hi
  have hs : Ioo (x-δ) (x+δ) ⊆ returns p := by
    intro y hy
    have hm : y ∈ Metric.ball x δ := by
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      constructor <;> linarith only [hy.1,hy.2]
    exact ⟨Ioo_subset_Icc_self (hh hm).1,(hh hm).2⟩
  apply lt_of_lt_of_le _ (measureReal_mono hs (returns_finite p))
  rw [Real.volume_real_Ioo]
  exact lt_max_of_lt_left (by linarith)

theorem returns_iff (hp : FirstZero p) (hl : 11/24 ≤ p) :
    volume.real (returns p) = 0 ↔ Interval p := by
  constructor
  · intro h
    by_contra hh
    exact (return_positive hp hh).ne' h
  · intro h
    have hu : returns p = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      exact ha.2 ⟨⟨hl.trans ha.1.1,ha.1.2⟩,h _ ha.1⟩
    rw [hu,measureReal_empty]

theorem single_iff (hp : FirstZero p) (hl : 11/24 ≤ p) :
    Interval p ↔ Tendsto (fun m => (missing m:ℝ)/(m:ℝ)) atTop (nhds 0) := by
  have ht : Tendsto (fun m => (missing m:ℝ)/(m:ℝ)) atTop
      (nhds (24*volume.real (returns p))) := by
    refine ((missing_limit hp hl).const_mul 24).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    field_simp
  rw [← returns_iff hp hl]
  constructor
  · intro h
    rwa [h,mul_zero] at ht
  · intro h
    linarith only [tendsto_nhds_unique ht h]

end
end Theory.KitaevPauli.Ring.Probe
