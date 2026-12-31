import ForwardEven

/-!
# Earlier returns control the current unmarked term

Each even return probability bounds the two following probabilities.
This gives a uniform bound by the cumulative past, without assuming that
consecutive probabilities decrease.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Theory.KitaevPauli.Ring.Forward
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Endpoint
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

theorem D_le (n k : ℕ) : D n k 0 ≤ 1 := by
  simpa [D_init] using D_even n 0 k

theorem R_one_nn (n k : ℕ) : 0 ≤ R n k 1 := by
  cases k with
  | zero => rw [R_empty n 1 (by decide : 0 < 1)]
  | succ k => exact le_trans (by norm_num) (R_one_min n k)

theorem R_one_max (n k : ℕ) : R n k 1 ≤ 2*(k:ℝ) := by
  induction k with
  | zero => simp [R_empty n 1 (by decide : 0 < 1)]
  | succ k ih =>
    rw [R_one,Nat.cast_add_one]
    linarith only [ih,D_le n k]

theorem R_one_even (n k : ℕ) : ((2*k:ℕ):ℝ)*D n (2*k) 0 ≤ R n (2*k) 1 := by
  induction k with
  | zero => simpa using R_one_nn n 0
  | succ k ih =>
    rw [show 2*(k+1)=2*k+2 by omega,R_one,R_one,Nat.cast_add,Nat.cast_ofNat]
    have h1 := mul_le_mul_of_nonneg_left (D_even n k 2) (by positivity : 0 ≤ ((2*k:ℕ):ℝ))
    linarith only [h1,ih,D_even n k 2,D_nonneg n (2*k+1) 0]

theorem D_control (n k : ℕ) : (k:ℝ)*D n k 0 ≤ R n k 1 := by
  obtain ⟨m,he | ho⟩ : ∃ m, k=2*m ∨ k=2*m+1 := ⟨k/2,by omega⟩
  · rw [he]; exact R_one_even n m
  rw [ho,R_one,Nat.cast_add_one]
  have h := mul_le_mul_of_nonneg_left (D_even n m 1) (by positivity : 0 ≤ ((2*m:ℕ):ℝ))
  linarith only [h,D_even n m 1,R_one_even n m,D_nonneg n (2*m) 0]


end
end Theory.KitaevPauli.Ring.Forward
