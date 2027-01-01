import CentralTest

/-!
# The first two moments of the number of copied moves
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.MarkRun
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Filter PathGap Central
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a r s t p q K x y α β d δ ε ξ η : ℝ}
variable {u v : Config n} {T : Finset (Fin (n+3))}

def weight (n k j i : ℕ) : ℕ :=
  extra n k i * (if i ≤ j then (k-i).choose (j-i) else 0)

theorem total (n k j : ℕ) :
    (∑ i ∈ Finset.range (k+1), weight n k j i) = count n k j :=
  (binomial_sum n k j).symm

theorem tag (n k j i : ℕ) :
    weight n k (j+1) i * (j+1-i) = (k-j) * weight n k j i := by
  unfold weight
  by_cases hi : i ≤ j
  · rw [ite_eq_left hi,ite_eq_left (show i ≤ j+1 by omega),
      show j+1-i = j-i+1 by omega,mul_assoc,Nat.choose_succ_right_eq]
    rw [show k-i-(j-i) = k-j by omega]
    ring
  rw [ite_eq_right hi,show j+1-i = 0 by omega]
  simp

theorem mean (n k j : ℕ) :
    (∑ i ∈ Finset.range (k+1), weight n k (j+1) i * (j+1-i)) =
      (k-j) * count n k j := by
  simp_rw [tag]
  rw [← Finset.mul_sum,total]

theorem second (n k j : ℕ) :
    (∑ i ∈ Finset.range (k+1), weight n k (j+2) i * (j+2-i)^2) =
      (k-(j+1)) * (count n k (j+1) + (k-j)*count n k j) := by
  rw [← mean,← total n k (j+1),← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ≤ j+1
  · rw [sq,← mul_assoc,tag n k (j+1), show j+2-i = 1+(j+1-i) by omega]
    ring
  have ht := tag n k (j+1) i
  rw [show j+2-i = 0 by omega,mul_zero] at ht
  rw [show j+2-i = 0 by omega,show j+1-i = 0 by omega]
  simpa using ht

theorem variance (s : Finset ℕ) (w f : ℕ → ℕ) :
    (∑ i ∈ s, w i * f i)^2 ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, w i * f i ^ 2 := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  rw [two_mul,two_mul,sq]
  nth_rw 2 [mul_comm (∑ i ∈ s, w i)]
  simp only [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have ht : 2 * f i * f j ≤ f i ^ 2 + f j ^ 2 := by
    have hh : 2 * (f i:ℤ) * f j ≤ (f i:ℤ) ^ 2 + (f j:ℤ) ^ 2 :=
      by nlinarith [sq_nonneg ((f i:ℤ) - f j)]
    exact_mod_cast hh
  nlinarith only [Nat.mul_le_mul_left (w i*w j) ht]

end
end Theory.KitaevPauli.Ring.MarkRun
