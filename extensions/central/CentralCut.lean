import CentralMass

/-!
# A substantial extra-move term cannot have too large an index
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Central
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Real PathGap
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

theorem exp_barrier (n : ℕ) :
    (2:ℝ)^(n+3) < (1/8:ℝ)^(n+3) * exp (3*((n+3:ℕ):ℝ)) := by
  rw [mul_comm (3:ℝ),exp_natCast_mul,← mul_pow]
  exact pow_lt_pow_left₀ (by linarith only [exp_three]) (by norm_num) (by omega)

theorem piece_barrier (hx : x ∈ Ico (0:ℝ) 1) (hy : y ∈ Ico (0:ℝ) 1)
    (hi : i ≤ steps n) (h : (1/8:ℝ)^(n+3) ≤ piece n i x)
    (hc : profile i (steps n) x * exp a ≤ profile i (steps n) y) :
    a < 3*((n+3:ℕ):ℝ) := by
  by_contra! hge
  apply (exp_barrier n).not_ge
  apply (mul_le_mul h (exp_le_exp.mpr hge) (exp_nonneg _) (piece_nonneg (Ico_subset_Icc_self hx) n i)).trans
  apply le_trans _ (piece_upper hy hi)
  rw [piece,piece,mul_assoc]
  exact mul_le_mul_of_nonneg_left hc (by positivity)

theorem large_tilt (hx : x ∈ Icc (0:ℝ) (1/12)) (hi : 2*(k:ℝ)*x ≤ i) :
    profile i k x * exp (4/35*(i:ℝ)) ≤ profile i k (3*x/2) := by
  have h1 : exp (2/5) ≤ 3/2 := by
    rw [← le_log_iff_exp_le (by norm_num : (0:ℝ)<3/2), Real.log_div (by norm_num) (by norm_num)]
    linarith only [log_three_gt_d9,log_two_lt_d9]
  have h2 : (1-x) * exp (-(4*x/7)) ≤ 1-3*x/2 := by
    rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    have hpos : 0 ≤ 1-3*x/2 := by linarith [hx.2]
    exact (show 1-x ≤ (1-3*x/2)*(4*x/7+1) by
      nlinarith only [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]).trans
      (mul_le_mul_of_nonneg_left (add_one_le_exp _) hpos)
  have h3 : x * exp (2/5) ≤ 3*x/2 := by linarith only [mul_le_mul_of_nonneg_left h1 hx.1]
  have he : 4/35*(i:ℝ) ≤ (i:ℝ)*(2/5) + (k:ℝ)*(-(4*x/7)) := by linarith
  apply (mul_le_mul_of_nonneg_left (exp_le_exp.mpr he)
    (profile_nonneg i k ⟨hx.1,by linarith [hx.2]⟩)).trans
  rw [profile,profile,exp_add,exp_natCast_mul,exp_natCast_mul,mul_mul_mul_comm,← mul_pow,← mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ (mul_nonneg hx.1 (exp_nonneg _)) h3 _)
    (pow_le_pow_left₀ (mul_nonneg (by linarith [hx.2]) (exp_nonneg _)) h2 _)
    (pow_nonneg (mul_nonneg (by linarith [hx.2]) (exp_nonneg _)) _)
    (pow_nonneg (by linarith [hx.1]) _)

theorem piece_before (hx : x ∈ Icc (0:ℝ) (1/12)) (hi : i ≤ steps n)
    (h : (1/8:ℝ)^(n+3) ≤ piece n i x) (hj : 27*(n+3) < j)
    (hu : (2*(steps n:ℝ)+1)*x ≤ j+1) : i ≤ j := by
  by_contra! hh
  have hg : (j+1:ℝ) ≤ i := by exact_mod_cast hh
  have hs : 27*((n+3:ℕ):ℝ) < j := by exact_mod_cast hj
  have hl := large_tilt (i := i) (k := steps n) hx (by linarith only [hx.1,hg,hu])
  have ht := piece_barrier ⟨hx.1,by linarith [hx.2]⟩
    ⟨by linarith [hx.1],by linarith [hx.2]⟩ hi h hl
  linarith

end
end Theory.KitaevPauli.Ring.Central
