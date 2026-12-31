import CentralHigh

/-!
# One passing coefficient gives a uniform bound on total energy
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Central
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Real PathGap
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

theorem trial_bound (n : ℕ) : trials n + 1 ≤ 4^(n+3) := by
  unfold trials steps
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show n.succ+3 = n+3+1 by omega,pow_succ 4]
    have ht : 3 ≤ n+3 := by omega
    nlinarith only [ih,ht,mul_self_le_mul_self (show (0:ℕ) ≤ 3 by omega) ht]

theorem high_mass (hx : x ∈ Ioc (0:ℝ) (1/12)) (h : High n (focus n x)) :
    1 ≤ (2:ℝ)^(34*(n+3)) * mass ((1-x)/2) n (steps n) := by
  have hc := Ioc_subset_Icc_self hx
  have hi : x ∈ Ioo (0:ℝ) 1 := ⟨hx.1,by linarith [hx.2]⟩
  have ha : (1-x)/2 ∈ Ioc (0:ℝ) (1/2) := ⟨by linarith [hi.2],by linarith [hi.1]⟩
  have ht := (high_iff hi _ _).mp h
  rw [scaled_term] at ht
  have hp := (index_mode n hc).lower (Ioo_subset_Ico_self hi)
  have hq : ((trials n:ℝ)+1) ≤ (4:ℝ)^(n+3) := by exact_mod_cast trial_bound n
  have hh := mul_le_mul hq ht (prob_nonneg (Ioo_subset_Icc_self hi) _ _) (by positivity)
  rw [← mul_assoc,show (4:ℝ) = 2^2 by norm_num,← pow_mul,← pow_add,
    show 2*(n+3)+32*(n+3) = 34*(n+3) by omega] at hh
  exact (hp.trans hh).trans (mul_le_mul_of_nonneg_left
    (term_le_mass ha (index_lt n hc).le) (by positivity))

theorem mass_energy (ha : α ∈ Ioo (0:ℝ) (1/2))
    (h : 1 ≤ (2:ℝ)^(34*(n+3)) * mass α n (steps n)) :
    2*ringE α n < 49/2 := by
  have h0 := root_nonneg ha n
  have ht := h.trans (mul_le_mul_of_nonneg_left (mass_bounds ha n _).2 (by positivity))
  rw [← mul_assoc, ← pow_add,show 34*(n+3)+(n+3) = 35*(n+3) by omega,
    pow_mul,steps,sq (n+3),pow_mul,← mul_pow,← one_pow (n+3)] at ht
  have h1 : (1:ℝ) ≤ 2^35 * root α n ^ (n+3) :=
    (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (show n+3 ≠ 0 by omega)).mp ht
  have hv : root α n ≤ exp (root α n-1) := by
    simpa only [sub_add_cancel] using add_one_le_exp (root α n-1)
  have he := pow_le_pow_left₀ h0 hv (n+3)
  rw [← exp_natCast_mul, show ((n+3:ℕ):ℝ)*(root α n-1) = -(2*ringE α n) by
      rw [root]; field_simp; ring, exp_neg] at he
  have hl := h1.trans (mul_le_mul_of_nonneg_left he (by positivity))
  rw [← div_eq_mul_inv,le_div_iff₀ (exp_pos _),one_mul] at hl
  have hlt := Real.log_le_log (exp_pos _) hl
  rw [log_exp,Real.log_pow] at hlt
  norm_num at hlt
  linarith only [hlt,log_two_lt_d9]

theorem high_density (hx : x ∈ Icc (0:ℝ) (1/12)) (h : High n (focus n x)) :
    ((n+3:ℕ):ℝ)*densityE ((1-x)/2) < 13 := by
  rcases hx.1.eq_or_lt with rfl|hl
  · rw [sub_zero,density_half]
    norm_num
  have ha : (1-x)/2 ∈ Ioo (0:ℝ) (1/2) := ⟨by linarith [hx.2],by linarith⟩
  have he := mass_energy ha (high_mass ⟨hl,hx.2⟩ h)
  have hb := (abs_le.mp (Theory.KitaevPauli.ring_error (Ioo_subset_Icc_self ha) n)).1
  have ht : sqrt 2 ≤ 3/2 := by
    nlinarith only [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have hw := mul_le_mul ht ha.2.le ha.1.le (by norm_num : (0:ℝ) ≤ 3/2)
  linarith only [he,hb,hw]

end
end Theory.KitaevPauli.Ring.Central
