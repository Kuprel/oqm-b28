import MeshSize

/-!
# A larger allowance for the finite ring energy
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Probe.Mesh
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Real PathGap Central Frontier Filter KitaevBlock.Tilt
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p q K x y z ε α β : ℝ}

theorem budget_exp : Real.exp (201/100) ≤ 15/2 := by
  have h := Real.log_le_log (by norm_num : (0:ℝ) < 2^29)
    (by norm_num : (2:ℝ)^29 ≤ (15/2)^10)
  rw [Real.log_pow,Real.log_pow] at h
  rw [← Real.le_log_iff_exp_le (by norm_num : (0:ℝ) < 15/2)]
  push_cast at h
  linarith only [h,log_two_gt_d9]

theorem budget_power (hN : 162 ≤ N) (ht : (N:ℝ)*(1-t) ≤ 99/50) :
    2/15 ≤ t^N := by
  have h : (162:ℝ) ≤ N := by exact_mod_cast hN
  have h0 : (0:ℝ) < N := by positivity
  have hp : 66/67 ≤ t := by
    apply le_of_mul_le_mul_left _ h0
    linarith only [ht,h]
  have h1 : 1 ≤ t*(1+201/100/(N:ℝ)) := by
    rw [mul_add,mul_one,← mul_div_assoc,← sub_le_iff_le_add',le_div_iff₀ h0]
    linarith only [ht,hp]
  have h2 : Real.exp (-(201/100/(N:ℝ))) ≤ t := by
    rw [Real.exp_neg,inv_eq_one_div,div_le_iff₀ (Real.exp_pos _)]
    apply h1.trans
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    simpa only [add_comm] using Real.add_one_le_exp (201/100/(N:ℝ))
  apply le_trans _ (pow_le_pow_left₀ (Real.exp_nonneg _) h2 N)
  rw [← Real.exp_natCast_mul, mul_neg,mul_div_cancel₀ _ h0.ne',Real.exp_neg,
    show (2:ℝ)/15 = (15/2:ℝ)⁻¹ by norm_num]
  exact (inv_le_inv₀ (by norm_num) (Real.exp_pos _)).mpr budget_exp

theorem budget_mass (hN : 162 ≤ n+3) (ha : α ∈ Ioc (0:ℝ) (1/2))
    (he : ringE α n ≤ 99/100) : (2/15:ℝ)^(n+3) ≤ mass α n (steps n) := by
  rcases ha.2.eq_or_lt with rfl|ht
  · exact (pow_le_one₀ (by norm_num) (by norm_num)).trans (end_bounds n _).1
  have hi : α ∈ Ioo (0:ℝ) (1/2) := ⟨ha.1,ht⟩
  have h1 : ((n+3:ℕ):ℝ)*(1-root α n) = 2*ringE α n := by
    rw [root]
    field_simp
    ring
  have hr := budget_power (t := root α n) hN (by linarith only [he,h1])
  apply le_trans _ (mass_bounds hi n _).1
  rw [steps,sq,pow_mul]
  exact pow_le_pow_left₀ (by norm_num) hr (n+3)

end
end Theory.KitaevPauli.Ring.Probe.Mesh
