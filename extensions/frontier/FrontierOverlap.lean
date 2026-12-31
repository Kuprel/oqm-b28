import FrontierLimit

/-!
# An integer measure of failure before a pass
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Frontier
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Real PathGap Central Filter
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p q K x y z ε α β : ℝ}

/-- Number of cells from the first failure through the last pass, inclusive.
This is zero if the passing indices form an initial segment. -/
def overlap (n : ℕ) : ℕ := lastPass n + 1 - firstFail n

theorem overlap_eq (n : ℕ) :
    (overlap n:ℝ) / spanN n = finalBound n - firstBound n := by
  rw [overlap,Nat.cast_sub (ends_order n),sub_div,finalBound,firstBound,point,point]
  ring

theorem overlap_limit (hp : FirstZero p) (hl : 11/24 < p) :
    Tendsto (fun n => (overlap n:ℝ) / spanN n) atTop (nhds (finalPoint-p)) :=
  (difference_limit hp hl).congr' (Eventually.of_forall fun n => (overlap_eq n).symm)

theorem pair_le_overlap (hi : i ∈ rejected n) (hj : j ∈ accepted n) :
    j + 1 - i ≤ overlap n :=
  by
    have hl := pass_le hj
    have hr := fail_le hi
    unfold overlap
    omega

theorem overlap_le_iff {b : ℕ} :
    overlap n ≤ b ↔ ∀ i j : ℕ, i ≤ j → j ≤ ceilingIndex n → ¬ High n i → High n j →
      j + 1 ≤ i + b := by
  constructor
  · intro h i j hij hj hi hh
    have hu := pair_le_overlap (in_rejected.mpr (.inr ⟨hij.trans hj,hi⟩))
      (in_accepted.mpr ⟨hj,hh⟩)
    omega
  · intro h
    by_cases ht : firstFail n ≤ lastPass n
    · have hs := in_accepted.mp (lastPass_mem n)
      have hu := (in_rejected.mp (firstFail_mem n)).resolve_left (by omega)
      have hh := h _ _ ht hs.1 hu.2 hs.2
      unfold overlap
      omega
    · unfold overlap
      omega

theorem overlap_zero_iff :
    overlap n = 0 ↔ ∀ j ≤ ceilingIndex n, High n j → ∀ i ≤ j, High n i := by
  rw [← Nat.le_zero,overlap_le_iff]
  constructor
  · intro h j hj hh i hi
    by_contra hu
    have := h i j hi hj hu hh
    omega
  · exact fun h i j hij hj hi hh => (hi (h j hj hh i hij)).elim

theorem overlap_vanishes (hp : FirstZero p) (hl : 11/24 < p) :
    Interval p ↔ Tendsto (fun n => (overlap n:ℝ) / spanN n) atTop (nhds 0) := by
  rw [interval_iff_final hp]
  have ht := overlap_limit hp hl
  constructor
  · intro h
    rwa [h,sub_self] at ht
  · exact fun h => sub_eq_zero.mp (tendsto_nhds_unique ht h)

end
end Theory.KitaevPauli.Ring.Frontier
