import ProbeInteger

/-!
# Mean number of extra moves among paths with a prescribed number of marks
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Growth
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Real PathGap Central Frontier Probe Filter
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N d : ℕ} {a b r s t c p q K x y z ε α β : ℝ}

def paths (n k j : ℕ) : ℝ := count n k j

def group (n k j i : ℕ) : ℝ :=
  ↑(extra n k i * (if i ≤ j then (k-i).choose (j-i) else (0 : ℕ)))

def mean (n k j : ℕ) : ℝ :=
  (∑ i ∈ Finset.range (k+1), (i:ℝ)*group n k j i) / paths n k j

theorem paths_pos (n : ℕ) (hj : j ≤ k) : 0 < paths n k j := by
  have h := lt_of_lt_of_le
    (Nat.mul_pos (by positivity : 0 < (n+3)^k) (Nat.choose_pos hj)) (copies n hj)
  unfold paths
  exact_mod_cast h

theorem group_nonneg (n k j i : ℕ) : 0 ≤ group n k j i := by unfold group; positivity

theorem sum_groups (n k j : ℕ) : (∑ i ∈ Finset.range (k+1), group n k j i) = paths n k j := by
  rw [paths,binomial_sum,Nat.cast_sum]
  rfl

theorem mean_nonneg (n k j : ℕ) : 0 ≤ mean n k j := by
  refine div_nonneg (Finset.sum_nonneg fun i _ => ?_) (Nat.cast_nonneg _)
  exact mul_nonneg (Nat.cast_nonneg _) (group_nonneg n k j i)

theorem mean_mul (n : ℕ) (hj : j ≤ k) :
    mean n k j * paths n k j = ∑ i ∈ Finset.range (k+1), (i:ℝ)*group n k j i :=
  div_mul_cancel₀ _ (paths_pos n hj).ne'

theorem group_step (n : ℕ) (hj : j < k) (i : ℕ) :
    (j+1-(i:ℝ)) * group n k (j+1) i = ((k:ℝ)-j) * group n k j i := by
  rcases le_or_gt i j with hi|hi
  · have h := Nat.choose_succ_right_eq (k-i) (j-i)
    rw [show k-i-(j-i) = k-j by omega,show j-i+1 = j+1-i by omega] at h
    rw [group,group,ite_eq_left (by omega : i ≤ j+1),ite_eq_left hi]
    rw [← Nat.cast_add_one,← Nat.cast_sub (by omega : i ≤ j+1),← Nat.cast_sub hj.le]
    norm_cast
    rw [mul_comm (j+1-i),mul_assoc,h]
    ring
  · by_cases he : i = j+1
    · subst i
      simp [group]
    · simp [group,show ¬i ≤ j+1 by omega,hi.not_ge]

theorem mean_step (n : ℕ) (hj : j < k) :
    (j+1-mean n k (j+1)) * paths n k (j+1) = ((k:ℝ)-j) * paths n k j := by
  rw [sub_mul,mean_mul n hj,← sum_groups,← sum_groups,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sub_mul,group_step n hj]

end
end Theory.KitaevPauli.Ring.Growth
