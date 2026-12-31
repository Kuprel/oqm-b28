import ForwardTop

/-!
# Initial conditions for the fourth and fifth differences
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Theory.KitaevPauli.Ring.Forward
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Endpoint
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

theorem base_eq (n k : ℕ) : allC n k 0 = 2^(n+2) * sites n ^ k := by
  unfold allC sites
  exact_mod_cast ordinary n k

theorem double_base (n k : ℕ) : allC n k 0 ^ 2 = 2^(n+2)*allC n (2*k) 0 := by
  rw [base_eq,base_eq,mul_comm 2 k,pow_mul]
  ring

theorem double_top (hc : 0 ≤ c) (h : c * allC n k 0 ≤ allC n k k) :
    c^2 * allC n (2*k) 0 ≤ allC n (2*k) (2*k) := by
  have he := (pow_le_pow_left₀ (mul_nonneg hc (base_pos n k).le) h 2).trans (top_square n k)
  rw [mul_pow,double_base] at he
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^(n+2))
  linarith only [he]

theorem top_two (n : ℕ) : 4 * allC n 2 0 ≤ allC n 2 2 := by
  have h : (2:ℝ)*allC n 1 0 ≤ allC n 1 1 := by rw [linear]; norm_num
  exact (by convert double_top (by norm_num) h using 1; norm_num)

theorem top_four (n : ℕ) : 16 * allC n 4 0 ≤ allC n 4 4 := by
  exact (by convert double_top (by norm_num) (top_two n) using 1; norm_num)

theorem top_five (n : ℕ) : 16 * allC n 5 0 ≤ allC n 5 5 := by
  rw [base_step n 4]
  linarith only [mul_le_mul_of_nonneg_left (top_four n) (sites_pos n).le,top_mono n 4]

theorem R_top (n k : ℕ) (h : c * allC n k 0 ≤ allC n k k) :
    k*c ≤ R n k k := by
  rw [R,le_div_iff₀ (base_pos ..),excess]
  have h0 : allC n k (k+1) = 0 := by simp [allC,count_zero]
  rw [h0]
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) k)]

theorem R_two_start (n : ℕ) : 8 ≤ R n 2 2 := by
  have h := R_top n 2 (top_two n)
  norm_num at h
  exact h

theorem R_four_start (n : ℕ) : 64 ≤ R n 4 4 := by
  have h := R_top n 4 (top_four n)
  norm_num at h
  exact h

theorem R_five_start (n : ℕ) : 80 ≤ R n 5 5 := by
  have h := R_top n 5 (top_five n)
  norm_num at h
  exact h


end
end Theory.KitaevPauli.Ring.Forward
