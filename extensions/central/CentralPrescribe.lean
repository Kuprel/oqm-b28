import CentralLocation
import CentralCost
import CentralCopies

/-!
# The main term supplies enough marked paths at a prescribed index
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Central
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Real PathGap
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

def scaled (n j : ℕ) (x : ℝ) : ℝ :=
  ((count n (steps n) j:ℝ) / ((n+3:ℕ):ℝ)^(steps n)) *
    profile j (trials n-j) x

theorem scaled_term (n j : ℕ) (x : ℝ) : scaled n j x = term n j ((1-x)/2) := by
  rw [scaled,term,show (1:ℝ)-2*((1-x)/2) = x by ring]

theorem fill_profile (hi : i ≤ j) (hj : j ≤ k) (x : ℝ) :
    profile i k x * profile (j-i) ((k-i)-(j-i)) x = profile j (2*k-j) x := by
  rw [profile,profile,profile,mul_mul_mul_comm,← pow_add,← pow_add,
    show i+(j-i) = j by omega, show k+((k-i)-(j-i)) = 2*k-j by omega]

theorem fill (hx : x ∈ Icc (0:ℝ) 1) (hi : i ≤ j) (hj : j ≤ steps n) :
    piece n i x * prob (steps n-i) (j-i) x ≤ scaled n j x := by
  rw [piece,prob,scaled,trials,mul_mul_mul_comm,fill_profile hi hj,div_mul_eq_mul_div]
  apply mul_le_mul_of_nonneg_right _ (profile_nonneg _ _ hx)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast copy_le n hi hj

theorem exp_eighteen (N : ℕ) : exp (18*(N:ℝ)) ≤ (2:ℝ)^(27*N) := by
  have h : (18:ℝ) ≤ 27 * log 2 := by linarith [log_two_gt_d9]
  rw [mul_comm (18:ℝ), exp_natCast_mul, pow_mul]
  apply pow_le_pow_left₀ (exp_nonneg _)
  apply (exp_le_exp.mpr h).trans
  rw [show (27:ℝ) = ((27:ℕ):ℝ) by norm_num,exp_natCast_mul,exp_log (by norm_num : (0:ℝ)<2)]

theorem cheap_fill (hx : x ∈ Ioo (0:ℝ) 1) (hx' : x ≤ 1/12)
    (hl : 27*(n+3) < j) (hj : j < steps n)
    (h1 : (j:ℝ) ≤ (2*(steps n:ℝ)+1)*x) (h2 : (2*(steps n:ℝ)+1)*x ≤ j+1)
    (hi : i ≤ j) (hi' : 5*i ≤ steps n) (h : (1/8:ℝ)^(n+3) ≤ piece n i x) :
    1 ≤ (2:ℝ)^(29*(n+3)) * prob (steps n-i) (j-i) x := by
  have hd := off_small hx (hi.trans hj.le) h ((show (i:ℝ) ≤ j by exact_mod_cast hi).trans h1)
  have hb := rounded_prob (by omega) hx hx' hl hj h1 h2 hi hi' hd
  have hk : ((steps n-i:ℕ):ℝ)+1 ≤ (4:ℝ)^(n+3) := by
    exact_mod_cast (show steps n-i+1 ≤ (4:ℕ)^(n+3) from
      (Nat.add_le_add_right (Nat.sub_le _ _) 1).trans (four_bound _))
  have hp := prob_nonneg (Ioo_subset_Icc_self hx) (steps n-i) (j-i)
  apply hb.trans
  rw [mul_comm (prob _ _ _),← mul_assoc,show 29*(n+3) = 2*(n+3)+27*(n+3) by omega,
    pow_add,pow_mul (2:ℝ) 2,show (2:ℝ)^2 = 4 by norm_num]
  exact mul_le_mul_of_nonneg_right (mul_le_mul hk (exp_eighteen _) (exp_nonneg _) (by positivity)) hp

end
end Theory.KitaevPauli.Ring.Central
