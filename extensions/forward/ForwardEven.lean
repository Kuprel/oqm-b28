import ForwardScale

/-!
# A return probability is bounded by every earlier even return probability
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Theory.KitaevPauli.Ring.Forward
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Endpoint
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

theorem kernel_zero (n : ℕ) :
    kernel 0 n *ᵥ (fun _ => 1) = sites n • (fun _ => 1) := by
  funext u
  rw [kernel_row]
  have h (b : Fin 2) : idle 0 b + jump 0 b = 1 := by
    unfold idle jump
    split <;> norm_num
  simp [h,sites]

theorem kernel_power (n k : ℕ) :
    (kernel 0 n)^k *ᵥ (fun _ => 1) = sites n ^ k • (fun _ => 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',← mulVec_mulVec,ih,mulVec_smul,kernel_zero,← mul_smul,pow_succ]

theorem no_marks (n k : ℕ) :
    (ret n k 0:ℝ) = singles n ⬝ᵥ ((kernel 0 n)^k *ᵥ singles n) := by
  have h : back 0 n k = (ret n k 0:ℝ) := by
    rw [back_formula,Finset.sum_eq_single 0]
    · simp [oneC]
    · intro i _ hne
      rw [zero_pow hne,mul_zero]
    simp
  have he (v : Config n → ℝ) : singles n ⬝ᵥ v = ∑ i, v (point i) := by
    simp only [singles,dotProduct,Finset.sum_mul,ite_mul,one_mul,zero_mul]
    rw [Finset.sum_comm]
    simp
  rw [← h, he]
  rfl

theorem split_return (n k l : ℕ) :
    (ret n (2*k+l) 0:ℝ) =
      fromOne 0 n k ⬝ᵥ ((kernel 0 n)^l *ᵥ fromOne 0 n k) := by
  rw [no_marks,fromOne,show 2*k+l=k+(l+k) by omega,pow_add,pow_add,
    ← mulVec_mulVec,← mulVec_mulVec]
  rw [dotProduct_mulVec,← mulVec_transpose,transpose_pow,kernel_symm]

theorem ret_even (n k l : ℕ) : (ret n (2*k+l) 0:ℝ) ≤ sites n ^ l * ret n (2*k) 0 := by
  rw [split_return,show (ret n (2*k) 0:ℝ) =
      fromOne 0 n k ⬝ᵥ fromOne 0 n k by
        simpa using split_return n k 0]
  exact rayleigh (fun _ => zero_lt_one) (entries_pow (kernel_nonneg le_rfl _) l)
    (by rw [transpose_pow,kernel_symm]) (kernel_power n l) _

theorem D_even (n k l : ℕ) : D n (2*k+l) 0 ≤ D n (2*k) 0 := by
  have hn := sites_pos n
  rw [D_ratio,D_ratio,div_le_div_iff₀ (by positivity) (by positivity),
    show 2*k+l+1=l+(2*k+1) by omega,pow_add (sites n) l]
  linarith only [mul_le_mul_of_nonneg_right (ret_even n k l)
    (by positivity : 0 ≤ sites n ^ (2*k+1))]


end
end Theory.KitaevPauli.Ring.Forward
