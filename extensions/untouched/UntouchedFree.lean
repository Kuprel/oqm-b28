import UntouchedPositive

/-! When the number of steps is below the site count the full multinomial baseline survives. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.Untouched
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Duo FirstHit
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
open Polynomial

theorem expand_three (n k : ℕ) :
    baseline n ^ k * ((2^(n+2):ℕ):Two) =
      ∑ r ∈ Finset.range (k+1), ((((2^(n+2)*(n+3)^k*k.choose r):ℕ):Two) *
        (C ((1+X)^(k-r)) * X^r)) := by
  rw [show baseline n = ((n+3:ℕ):Two)*(X+C (1+X)) by simp only [baseline,C_add,C_1];ring]
  have hp (x y : Two) : (x*y)^k = x^k*y^k := mul_pow x y k
  have ha := add_pow (X : Two) (C (1+X)) k
  rw [hp,ha,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [C_pow,Nat.cast_mul,Nat.cast_pow]
  ring

theorem multi_count (n k i j : ℕ) (hi : i ≤ k) :
    cell (baseline n ^ k * ((2^(n+2):ℕ):Two)) i j =
      2^(n+2)*(n+3)^k*k.choose i*(k-i).choose j := by
  rw [expand_three,FirstHit.sum_cell,Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))]
  · rw [nat_cell,cell,coeff_C_mul_X_pow,ite_eq_left rfl,coeff_one_add_X_pow,Nat.cast_id]
  · intro b _ hb
    rw [nat_cell,cell,coeff_C_mul_X_pow,ite_eq_right (Ne.symm hb),coeff_zero,mul_zero]

theorem multinomial (n k i j : ℕ) (hk : k < n+3) :
    2^(n+2)*(n+3)^k*k.choose i*(k-i).choose j ≤ entry n k i j := by
  by_cases hi : i ≤ k
  · rw [← multi_count n k i j hi]
    exact baseline_bound n k hk i j
  · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge hi)]

end
end Theory.KitaevPauli.Ring.Untouched
