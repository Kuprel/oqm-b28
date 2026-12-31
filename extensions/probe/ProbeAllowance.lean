import ProbeEnergy

/-!
# A uniform lower bound on the normalized path sum
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Probe
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Real PathGap Central Frontier Filter
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p q K x y z ε α β : ℝ}

theorem terms_le (hN : 5 ≤ N) : N^2+1 ≤ 2^N := by
  induction N, hN using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ 2]
    nlinarith only [ih,hn,Nat.mul_le_mul_right n hn]

theorem exp_allowance : Real.exp (5/4) ≤ 4 := by
  rw [← Real.le_log_iff_exp_le (by norm_num : (0:ℝ) < 4),show (4:ℝ) = 2^2 by norm_num,
      Real.log_pow]
  norm_num
  linarith only [log_two_gt_d9]

theorem power_allowance (hN : 5 ≤ N) (ht : (N:ℝ)*(1-t) ≤ 1) :
    1/4 ≤ t^N := by
  have h : (5:ℝ) ≤ N := by exact_mod_cast hN
  have h0 : (0:ℝ) < N := by positivity
  have hp : 4/5 ≤ t := by
    apply le_of_mul_le_mul_left _ h0
    linarith only [ht,h]
  have h1 : 1 ≤ t*(1+5/4/(N:ℝ)) := by
    rw [mul_add,mul_one,← mul_div_assoc,← sub_le_iff_le_add',le_div_iff₀ h0]
    linarith only [ht,hp]
  have h2 : Real.exp (-(5/4/(N:ℝ))) ≤ t := by
    rw [Real.exp_neg,inv_eq_one_div,div_le_iff₀ (Real.exp_pos _)]
    apply h1.trans
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    simpa only [add_comm] using Real.add_one_le_exp (5/4/(N:ℝ))
  apply le_trans _ (pow_le_pow_left₀ (Real.exp_nonneg _) h2 N)
  rw [← Real.exp_natCast_mul, mul_neg,mul_div_cancel₀ _ h0.ne',Real.exp_neg,one_div]
  exact (inv_le_inv₀ (by norm_num) (Real.exp_pos _)).mpr exp_allowance

theorem mass_allowance (hN : 5 ≤ n+3) (ha : α ∈ Ioc (0:ℝ) (1/2))
    (he : ringE α n ≤ 1/2) : (1/4:ℝ)^(n+3) ≤ mass α n (steps n) := by
  rcases ha.2.eq_or_lt with rfl|ht
  · exact (pow_le_one₀ (by norm_num) (by norm_num)).trans (end_bounds n _).1
  have hi : α ∈ Ioo (0:ℝ) (1/2) := ⟨ha.1,ht⟩
  have h1 : ((n+3:ℕ):ℝ)*(1-root α n) = 2*ringE α n := by
    rw [root]
    field_simp
    ring
  have hr := power_allowance (t := root α n) hN (by linarith only [he,h1])
  apply le_trans _ (mass_bounds hi n _).1
  rw [steps,sq,pow_mul]
  exact pow_le_pow_left₀ (by norm_num) hr (n+3)

theorem many_pieces (hN : 5 ≤ n+3) :
    ((steps n+1:ℕ):ℝ) * (1/8:ℝ)^(n+3) ≤ (1/4:ℝ)^(n+3) := by
  have h : ((steps n+1:ℕ):ℝ) ≤ (2:ℝ)^(n+3) := by exact_mod_cast terms_le hN
  apply (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (1/8:ℝ)^(n+3))).trans
  rw [← mul_pow]
  norm_num

end
end Theory.KitaevPauli.Ring.Probe
