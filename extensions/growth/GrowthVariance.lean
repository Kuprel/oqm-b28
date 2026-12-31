import GrowthMean

/-!
# The increment of the conditional mean is a variance
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Growth
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Real PathGap Central Frontier Probe Filter
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N d : ℕ} {a b r s t c p q K x y z ε α β : ℝ}

theorem centered (n : ℕ) (hj : j ≤ k) (x : ℝ) :
    (∑ i ∈ Finset.range (k+1), ((i:ℝ)-x)*group n k j i) =
      (mean n k j-x)*paths n k j := by
  simp only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,sum_groups,mean_mul n hj]

theorem variance (n : ℕ) (hj : j < k) :
    (∑ i ∈ Finset.range (k+1), ((i:ℝ)-mean n k (j+1))^2 * group n k (j+1) i) =
      ((k:ℝ)-j)*(mean n k (j+1)-mean n k j)*paths n k j := by
  let x := mean n k (j+1)
  calc
    _ = ∑ i ∈ Finset.range (k+1), ((j+1-x)*(((i:ℝ)-x)*group n k (j+1) i)
        - ((k:ℝ)-j)*(((i:ℝ)-x)*group n k j i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      change ((i:ℝ)-x)^2 * _ = _
      linear_combination (x-(i:ℝ)) * group_step n hj i
    _ = _ := by
      rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,
        centered n hj,centered n hj.le]
      unfold x
      ring

theorem mean_next (n : ℕ) (hj : j < k) : mean n k j ≤ mean n k (j+1) := by
  have h : 0 ≤ ((k:ℝ)-j)*(mean n k (j+1)-mean n k j)*paths n k j := by
    rw [← variance n hj]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (group_nonneg _ _ _ _)
  have hu := nonneg_of_mul_nonneg_left h (paths_pos n hj.le)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hu (sub_pos.mpr (by exact_mod_cast hj)))

theorem mean_mono (n : ℕ) (h : i ≤ j) (hj : j ≤ k) :
    mean n k i ≤ mean n k j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (mean_next n hj)

end
end Theory.KitaevPauli.Ring.Growth
