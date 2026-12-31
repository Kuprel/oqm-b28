import PascalCounts

/-!
# Sharp bound by the negative binomial coefficients
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Pascal
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y α β : ℝ}

def ways (k j : ℕ) := (k+j-1).choose j

theorem ways_zero (k : ℕ) : ways k 0 = 1 := by simp [ways]

theorem ways_pos (hk : 0 < k) (j : ℕ) : 0 < ways k j :=
  Nat.choose_pos (by omega : j ≤ k+j-1)

theorem ways_add (k j : ℕ) :
    ways (k+1) (j+1) = ways (k+1) j + ways k (j+1) := by
  rw [ways,ways,ways,show k+1+(j+1)-1 = (k+j)+1 by omega,
    show k+1+j-1=k+j by omega,show k+(j+1)-1=k+j by omega]
  exact Nat.choose_succ_succ _ _

theorem ways_step (hk : 0 < k) (j : ℕ) :
    (j+1) * ways k (j+1) = (k+j)*ways k j := by
  have h₁ := Nat.choose_succ_right_eq (k+j) j
  have h₂ := Nat.choose_mul_succ_eq (k+j-1) j
  rw [show k+j-1+1=k+j by omega] at h₂
  rw [ways,ways,show k+(j+1)-1=k+j by omega,mul_comm (j+1),h₁,← h₂,mul_comm]

theorem cap (n k j : ℕ) :
    allCount n k j ≤ 2^(n+2)*(n+3)^k*ways k j := by
  induction k generalizing j with
  | zero =>
    cases j with
    | zero => simp [nil,ways_zero]
    | succ j => rw [high n (Nat.succ_pos j)];exact Nat.zero_le _
  | succ k ih =>
    induction j with
    | zero => simp [no_reset,ways_zero]
    | succ j hj =>
      refine (count_le n k j).trans ?_
      refine (Nat.add_le_add (Nat.mul_le_mul_left _ (ih (j+1))) hj).trans ?_
      rw [ways_add,pow_succ]
      exact le_of_eq (by ring)

theorem two_loss (n k : ℕ) :
    allCount n (k+1) 2 + 2^(n+2)*ends n k 0 ≤
      2^(n+2)*(n+3)^(k+1)*ways (k+1) 2 := by
  rw [recurrence n k 0]
  refine (Nat.add_le_add (Nat.mul_le_mul_left _ (cap n k 2)) (cap n (k+1) 1)).trans ?_
  rw [ways_add k 1,pow_succ]
  exact le_of_eq (by ring)

end
end Theory.KitaevPauli.Ring.Pascal
