import VoterBounds
import GrowthReturn

/-!
# How many positions would have to beat the first
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Voter
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Polynomial
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N d : ℕ} {a b r s t c p q K x y z ε α β : ℝ}

open Growth

/-- A difference in the number of tagged paths of at least a fixed fraction
of the free count with two more marks. The comparison uses two adjacent mark totals. -/
def late (n k d j : ℕ) : Finset ℕ :=
  (Finset.range (k+1)).filter fun i =>
    4*d*pairWays n k 0 j + count n (k+1) (j+2) < 4*d*pairWays n k i j

theorem late_iff (n k d j i : ℕ) :
    i ∈ late n k d j ↔ i ≤ k ∧
      4*d*pairWays n k 0 j + count n (k+1) (j+2) < 4*d*pairWays n k i j := by
  simp [late]

theorem zero_not_late (n k d j : ℕ) : 0 ∉ late n k d j := by
  simp [late]

theorem positions_upper (n k d j : ℕ) :
    4*d*(∑ i ∈ Finset.range (k+1), pairWays n k i j) ≤
      (k+1)*(4*d*count n (k+1) (j+1) + count n (k+1) (j+2)) +
        (late n k d j).card*(4*d*count n (k+1) (j+2)) := by
  let base := 4*d*count n (k+1) (j+1) + count n (k+1) (j+2)
  let gain := 4*d*count n (k+1) (j+2)
  have hi (i : ℕ) (hi : i ∈ Finset.range (k+1)) :
      4*d*pairWays n k i j ≤ base + if i ∈ late n k d j then gain else 0 := by
    have hle : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    split
    · have hx := Nat.mul_le_mul_left (4*d) (pair_cap n k j hle)
      rw [mul_add] at hx
      unfold base gain
      omega
    next he =>
      rw [late_iff,not_and] at he
      have hv := le_of_not_gt (he hle)
      exact (hv.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (first_cap n k j)) _)).trans
        (Nat.le_add_right _ _)
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum hi).trans_eq ?_
  rw [Finset.sum_add_distrib,← Finset.sum_filter]
  have hh : (Finset.range (k+1)).filter (fun i => i ∈ late n k d j) = late n k d j := by
    ext i
    simp [late]
  rw [hh]
  simp [base,gain]

theorem positions_lower (n : ℕ) (hj : j+2 ≤ k+1)
    (hv : ¬ Quiet n (k+1) d (j+2)) :
    (k+1)*(4*d*count n (k+1) (j+1) + 2*count n (k+1) (j+2)) <
      4*d*(∑ i ∈ Finset.range (k+1), pairWays n k i j) := by
  rw [Quiet,show j+2-1 = j+1 by omega] at hv
  have ht := Nat.mul_lt_mul_of_pos_left (not_le.mp hv) (by decide : 0 < 2)
  have ha := congrArg (fun a : ℕ => 2*d*a) (total_pairWays n k j)
  have hb := congrArg (fun a : ℕ => 2*d*a*count n (k+1) (j+1))
    (show 2*(k+1)+1-(j+2) + (j+1) = 2*(k+1) by omega)
  nlinarith only [ha,hb,ht]

theorem many_positions (n : ℕ) (hj : j+2 ≤ k+1)
    (hv : ¬ Quiet n (k+1) d (j+2)) :
    k+1 < 4*d*(late n k d j).card := by
  have h := (positions_lower n hj hv).trans_le (positions_upper n k d j)
  have h' : (k+1)*count n (k+1) (j+2) <
      4*d*(late n k d j).card*count n (k+1) (j+2) := by
    nlinarith only [h]
  exact lt_of_mul_lt_mul_right h' (Nat.zero_le _)

end
end Theory.KitaevPauli.Ring.Voter
