import VoterEnds

/-!
# The exact allowance for late positions
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Voter
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Polynomial
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N d : ℕ} {a b r s t c p q K x y z ε α β : ℝ}

def pairWays (n k i j : ℕ) : ℕ := ways n k i (j+1) + ways n k i j

theorem first_ways (n k j : ℕ) :
    count n (k+1) (j+1) = pairWays n k 0 j + 2^(n+2) * ret n k j := by
  rw [count,first_balance,add_mul,one_mul,coeff_add,coeff_add,coeff_X_mul,coeff_C_mul,coeff_X_mul]
  simp only [pairWays,ways,Nat.sub_zero,ret]

theorem last_ways (n k j : ℕ) :
    ways n k k j = (n+3) * count n k j := by
  rw [ways,Nat.sub_self,last_tagged,coeff_C_mul,count]

theorem total_pairWays (n k j : ℕ) :
    (j+2)*count n (k+1) (j+2) + (j+1)*count n (k+1) (j+1) =
      2 * ∑ i ∈ Finset.range (k+1), pairWays n k i j := by
  rw [derivative_ways n k (j+1),derivative_ways n k j]
  simp only [pairWays,Finset.sum_add_distrib,mul_add]

/-- The singleton paths give the exact tolerance in the adjacent count test. -/
theorem comparison_iff (n : ℕ) (h : j < k) :
    ((j+2) * count n (k+1) (j+2) ≤ (2*(k+1)-(j+1))*count n (k+1) (j+1)) ↔
    (∑ i ∈ Finset.range (k+1), pairWays n k i j) ≤
      (k+1) * (pairWays n k 0 j + 2^(n+2) * ret n k j) := by
  rw [← first_ways]
  have hm : 2*(k+1)-(j+1)+(j+1) = 2*(k+1) := by omega
  have he := congrArg (fun a => a * count n (k+1) (j+1)) hm
  rw [add_mul (2*(k+1)-(j+1)),mul_assoc 2 (k+1)] at he
  have hf := total_pairWays n k j
  omega

/-- No allowance is needed if the first position beats the average at both indices. -/
theorem comparison_gain (n k j : ℕ)
    (h : (∑ i ∈ Finset.range (k+1), pairWays n k i j) ≤ (k+1)*pairWays n k 0 j) :
    (j+2)*count n (k+1) (j+2) + (j+1)*count n (k+1) (j+1) +
      2*(k+1)*(2^(n+2) * ret n k j) ≤ 2*(k+1)*count n (k+1) (j+1) := by
  rw [total_pairWays,first_ways,mul_add (2*(k+1)),mul_assoc 2 (k+1) (pairWays _ _ _ _)]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _

end
end Theory.KitaevPauli.Ring.Voter
