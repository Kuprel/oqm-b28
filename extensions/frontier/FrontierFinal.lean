import FrontierGrid
import Kitaev.Cut.Extremes

/-!
# The rightmost boundary of positive energy
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Frontier
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Real PathGap Central Filter
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p q K x y z ε α β : ℝ}

def positiveSet := {a : ℝ | a ∈ Icc 0 (1/2:ℝ) ∧ 0 < densityE a}

def finalPoint : ℝ := sSup positiveSet

theorem origin_positive : 0 ∈ positiveSet :=
  ⟨⟨le_rfl,by norm_num⟩,by rw [KitaevLimit.density_origin]; norm_num⟩

theorem positive_bdd : BddAbove positiveSet :=
  ⟨1/2,fun _ h => h.1.2⟩

theorem le_finalPoint (ha : α ∈ positiveSet) : α ≤ finalPoint :=
  le_csSup positive_bdd ha

theorem finalPoint_mem : finalPoint ∈ Icc (0:ℝ) (1/2) :=
  ⟨le_finalPoint origin_positive,
    csSup_le ⟨_,origin_positive⟩ (fun _ h => h.1.2)⟩

theorem near_finalPoint (h : a < finalPoint) : ∃ α ∈ positiveSet, a < α :=
  exists_lt_of_lt_csSup (show positiveSet.Nonempty from ⟨_,origin_positive⟩) h

theorem above_final (ha : α ∈ Ioc finalPoint (1/2:ℝ)) : densityE α = 0 := by
  have hh : α ∈ Icc (0:ℝ) (1/2) := ⟨finalPoint_mem.1.trans ha.1.le,ha.2⟩
  refine le_antisymm (le_of_not_gt ?_) (density_nonneg hh)
  exact fun h => ha.1.not_ge (le_finalPoint ⟨hh,h⟩)

theorem final_interval : Interval finalPoint := by
  intro a ha
  rcases ha.1.eq_or_lt with he|he
  · subst a
    by_cases h : finalPoint = 1/2
    · rw [h,density_half]
    have hs : finalPoint < 1/2 := finalPoint_mem.2.lt_of_ne h
    by_contra hn
    have hp := (density_nonneg finalPoint_mem).lt_of_ne (Ne.symm hn)
    obtain ⟨δ,hδ,ht⟩ := (Metric.continuousWithinAt_iff.mp
      (KitaevLimit.density_continuous _ finalPoint_mem)) _ hp
    obtain ⟨x,hx,hx'⟩ := exists_between
      (lt_min hs (show finalPoint < finalPoint+δ by linarith))
    have h0 := (lt_min_iff.mp hx').1
    have hu := ht (show x ∈ Icc (0:ℝ) (1/2) from
      ⟨finalPoint_mem.1.trans hx.le,h0.le⟩)
      (by rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hx)];linarith [(lt_min_iff.mp hx').2])
    rw [Real.dist_eq,above_final ⟨hx,h0.le⟩,zero_sub,abs_neg,abs_of_pos hp] at hu
    exact (lt_irrefl _) hu
  · exact above_final ⟨he,ha.2⟩

theorem first_le_final (hp : FirstZero p) : p ≤ finalPoint :=
  hp.2 ⟨finalPoint_mem,final_interval _ ⟨le_rfl,finalPoint_mem.2⟩⟩

theorem interval_iff_final (hp : FirstZero p) : Interval p ↔ finalPoint = p := by
  constructor
  · intro hi
    refine le_antisymm (csSup_le ⟨_,origin_positive⟩ ?_) (first_le_final hp)
    intro x hx
    exact le_of_not_gt (fun h => hx.2.ne' (hi x ⟨h.le,hx.1.2⟩))
  · exact fun h => h ▸ final_interval

end
end Theory.KitaevPauli.Ring.Frontier
