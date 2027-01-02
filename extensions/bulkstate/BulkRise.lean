import BulkField

/-! A return to positive density forces a steep increase across every point of a short interval. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Theory.KitaevBlock.Bulk
open Matrix ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev KitaevBound KitaevLimit
open Qubit (σx σy σz)
open Surface _root_.Theory.KitaevBlock.Tilt Set Filter KitaevPauli
open scoped ComplexOrder Topology MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {n m d i : ℕ} {α t : ℝ}
variable {x y a b M : ℝ}

theorem trial (hy : y ∈ Ioc (0:ℝ) (1/2)) (hx : x ∈ Ioc (0:ℝ) (1/2)) :
    2*y^2*(densityE x - densityE y) ≤
    (x-y)*(2*(x+y)*densityE y - 2*x*field y + (x-y)) := by
  have h := scaled (Ioc_subset_Icc_self hy)
    (show 1+(y/x-1) ≠ 0 by rw [add_sub_cancel]; exact (div_pos hy.1 hx.1).ne')
  have v := mul_le_mul_of_nonneg_left (minimizes y (Ioc_subset_Icc_self hx))
    (sq_nonneg (y/x))
  rw [add_sub_cancel,div_div_eq_mul_div,mul_div_cancel_left₀ _ hy.1.ne'] at h
  rw [h] at v
  have := hx.1
  field_simp at v
  linarith only [v]

theorem log_lower (hy : y ∈ Icc (0:ℝ) (1/2)) (he : 0 < densityE y) :
    1/2 ≤ -Real.log (densityE y) := by
  have r := mul_nonneg hy.1 (sub_nonneg.mpr (hy.2.trans (by norm_num : (1:ℝ)/2 ≤ 1)))
  linarith only [Real.log_le_sub_one_of_pos he,density_upper hy,r]

theorem short_exp {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    t/2 ≤ 1-Real.exp (-t) := by
  have k : 1 ≤ (1-t/2)*Real.exp t := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp t)
      (show 0 ≤ 1-t/2 by linarith)
    linarith only [h,mul_nonneg ht (sub_nonneg.mpr ht')]
  rw [Real.exp_neg,le_sub_comm,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  simpa only [mul_comm] using k

theorem rising_log (hM : 0 < M) (hxy : y < x) (hl : M*(x-y) ≤ 1)
    (hy : y ∈ Icc (0:ℝ) (1/2)) (he : 0 < densityE y) (he' : 0 < densityE x)
    (h : densityE y ^ Real.exp (M*y) ≤ densityE x ^ Real.exp (M*x)) :
    M/2 * (x-y) * (densityE y * (-Real.log (densityE y))) ≤ densityE x - densityE y := by
  have l := Real.log_le_log (Real.rpow_pos_of_pos he _) h
  rw [Real.log_rpow he,Real.log_rpow he'] at l
  have k : Real.exp (-(M*(x-y))) * Real.log (densityE y) ≤ Real.log (densityE x) := by
    apply le_of_mul_le_mul_left _ (Real.exp_pos (M*x))
    rw [← mul_assoc,← Real.exp_add,show M*x + -(M*(x-y)) = M*y by ring]
    exact l
  have r := mul_le_mul_of_nonneg_right (short_exp (mul_pos hM (sub_pos.mpr hxy)).le hl)
    (le_trans (by norm_num : (0:ℝ) ≤ 1/2) (log_lower hy he))
  have c := Real.log_le_sub_one_of_pos (div_pos he' he)
  rw [Real.log_div he'.ne' he.ne'] at c
  have v : M*(x-y)/2 * (-Real.log (densityE y)) ≤ densityE x/densityE y - 1 := by
    linarith only [r,k,c]
  have u := mul_le_mul_of_nonneg_right v he.le
  rw [sub_mul,div_mul_cancel₀ _ he.ne'] at u
  linarith only [u]

theorem rising_point (ha : 0 < a) (hab : a < b) (hb : b ≤ 1/2)
    (hz : densityE a = 0) (he : 0 < densityE b) (M : ℝ) :
    ∃ x ∈ Ioc a b, 0 < densityE x ∧
      ∀ y ∈ Icc a b, densityE y ^ Real.exp (M*y) ≤ densityE x ^ Real.exp (M*x) := by
  have hd : ContinuousOn densityE (Icc a b) :=
    density_continuous.mono (Icc_subset_Icc ha.le hb)
  have hf : ContinuousOn (fun z => densityE z ^ Real.exp (M*z)) (Icc a b) :=
    hd.rpow (by fun_prop) fun _ _ => Or.inr (Real.exp_pos _)
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hf
  have h0 : 0 < densityE x ^ Real.exp (M*x) :=
    (Real.rpow_pos_of_pos he _).trans_le (hm (right_mem_Icc.mpr hab.le))
  have h1 : 0 < densityE x := by
    refine lt_of_le_of_ne (density_nonneg (Icc_subset_Icc ha.le hb hx)) ?_
    intro e
    rw [← e,Real.zero_rpow (Real.exp_pos _).ne'] at h0
    exact h0.false
  exact ⟨x,⟨hx.1.lt_of_ne fun e => h1.ne' (e ▸ hz),hx.2⟩,h1,fun _ h => hm h⟩

end
end Theory.KitaevBlock.Bulk
