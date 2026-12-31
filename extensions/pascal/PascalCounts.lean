import PascalBalance

/-!
# Endpoint losses and the first two counts
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Pascal
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y α β : ℝ}

open Polynomial

theorem free_nil (n : ℕ) : free n 0 = C (2^(n+2) : ℕ) := by
  simp [free,moves,states]

theorem nil (n : ℕ) : allCount n 0 0 = 2^(n+2) := by
  rw [allCount,free_nil,coeff_C_zero]

theorem unit_step (n k : ℕ) : allCount n (k+1) 0 = (n+3)*allCount n k 0 ∧
    allCount n (k+1) 1 = (n+3)*allCount n k 1 + allCount n (k+1) 0 := by
  have he (i : ℕ) := congrArg (fun p : ℕ[X] => p.coeff i) (transfer n k)
  constructor
  · simpa [coeff_X_pow_mul',allCount] using (he 0).symm
  have h := (he 1).symm
  rw [coeff_add,coeff_C_mul,coeff_add,coeff_C_mul,coeff_X_mul (free n (k+1)) 0] at h
  simpa [allCount,coeff_X_pow_mul'] using h

theorem recurrence (n k j : ℕ) :
    allCount n (k+1) (j+2) + 2^(n+2)*ends n k j =
    (n+3)*allCount n k (j+2) + allCount n (k+1) (j+1) := by
  have h := congrArg (fun p : ℕ[X] => p.coeff (j+2)) (transfer n k).symm
  rw [coeff_add,coeff_C_mul,coeff_X_pow_mul,coeff_add,coeff_C_mul,coeff_X_mul] at h
  exact h

theorem no_reset (n k : ℕ) : allCount n k 0 = 2^(n+2)*(n+3)^k := by
  induction k with
  | zero => simp [nil]
  | succ k ih => rw [(unit_step n k).1,ih,pow_succ];ring

theorem one_reset (n k : ℕ) : allCount n k 1 = k * allCount n k 0 := by
  induction k with
  | zero => rw [high n (by decide : 0 < 1),zero_mul]
  | succ k ih => rw [(unit_step n k).2,ih,(unit_step n k).1];ring

theorem count_le (n k j : ℕ) :
    allCount n (k+1) (j+1) ≤ (n+3)*allCount n k (j+1) + allCount n (k+1) j := by
  cases j with
  | zero => exact (unit_step n k).2.le
  | succ j => exact (Nat.le_add_right _ _).trans (recurrence n k j).le

end
end Theory.KitaevPauli.Ring.Pascal
