import TerminalUpper

/-!
# A family of adjacent coefficient estimates
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevPauli.Ring.Terminal
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

theorem tangent_sum (ha : 0 ≤ a) (hd : 1+2*Real.exp (-a) ≤ d) (n k j : ℕ) (t : ℝ) :
    (1+t)*(count n k (j+1):ℝ) - 2*a*(((k:ℝ)-j)*count n k j) ≤
      (Fintype.card (Config n):ℝ) * (Real.exp t * scale n k (j+1) d) := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun w _ => tangent_bound ha hd n k (j+1) t w
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  simpa only [tangent,debit,Finset.sum_sub_distrib,← Finset.mul_sum,entry_sum] using h

theorem scale_strict (n : ℕ) (hj : 0 < j) (hk : j ≤ k)
    (hd : 0 ≤ d) (hb : Real.exp b * d < c) :
    Real.exp (j*b) * scale n k j d < scale n k j c := by
  have h := pow_lt_pow_left₀ hb (mul_nonneg (Real.exp_pos b).le hd) hj.ne'
  have h0 : 0 < k.choose j := Nat.choose_pos hk
  unfold scale
  rw [Real.exp_natCast_mul,mul_left_comm,← mul_pow]
  exact mul_lt_mul_of_pos_left h (by positivity)

/-- This estimate works without restricting the size or the number of steps. -/
theorem compare (ha : 0 ≤ a) (hd : 1+2*Real.exp (-a) ≤ d)
    (hc : 0 < c) (hc' : c^2 ≤ 3) (hb : Real.exp b * d < c)
    (n : ℕ) (hj : j < k) :
    b * (j+1:ℕ) * count n k (j+1) < 2*a*(((k:ℝ)-j)*count n k j) := by
  have hd0 : 0 ≤ d := by linarith only [hd,Real.exp_pos (-a)]
  have h := tangent_sum ha hd n k j ((j+1:ℕ)*b)
  have h' := scale_strict n (Nat.succ_pos j) hj hd0 hb
  have hcard : (0:ℝ) < Fintype.card (Config n) := by positivity
  have g := (h.trans_lt (mul_lt_mul_of_pos_left h' hcard)).trans_le (lower n k (j+1) hc hc')
  linarith only [g]

theorem values :
    1+2*Real.exp (-(13*Real.log (6/5))) ≤ 19/16 ∧
    Real.exp (2*Real.log (6/5)) * (19/16) < 12/7 := by
  have e (m : ℕ) : Real.exp (m*Real.log (6/5)) = (6/5)^m := by
    rw [Real.exp_natCast_mul,Real.exp_log (by norm_num)]
  have p := e 13
  have q := e 2
  norm_num at p q
  rw [Real.exp_neg,p,q]
  norm_num

end
end Theory.KitaevPauli.Ring.Terminal
