import InsetGuardSolve

/-!
# A numerical bound on the inverse at the zero letter

The factor in the stability test provides bounds in both directions
between its norm and the absolute values of individual coordinates.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Inset.Machine.StrictRun
open Guard Finset Matrix Defect
noncomputable section
variable {s : Dyadic.Data} {n : ℕ} {V : Proposal}


theorem sum_bound {I : Type} [Fintype I] {f : I → ℝ} {C : ℝ}
    (h : ∀ i, f i ≤ C) : ∑ i, f i ≤ Fintype.card I * C := by
  simpa using (Finset.sum_le_sum (s:=univ) (fun i _ => h i))

theorem entry_bd (h : Accepted s n V) (i j : Fin n) :
    |Guard.base n V.fwd i j| ≤ 32 := by
  have g := (h.input i.isLt).small j j.isLt
  have t : |(Guard.elem (V.fwd i) j : ℝ)| ≤ 2^25 := by exact_mod_cast g
  simp only [Guard.base,Guard.scale,Matrix.of_apply,abs_div,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<2)]
  rw [div_le_iff₀ (by positivity)]
  norm_num at t ⊢
  exact t

theorem vector_bd (h : Accepted s n V) (i : Fin n) :
    ‖factor (Guard.base n V.fwd) (standard n i)‖ ≤ 2048 := by
  have le : (n:ℝ) ≤ 2048 := by exact_mod_cast h.size
  have hs := sum_bound (fun j => sq_le_sq.mpr ((entry_bd h i j).trans
    (le_abs_self (32:ℝ))))
  rw [Fintype.card_fin] at hs
  have he : ‖factor (Guard.base n V.fwd) (standard n i)‖^2 =
      ∑ j : Fin n, (Guard.base n V.fwd i j)^2 := by
    rw [← energy_diag,energy_entry,innerRow]
    simp only [sq]
  nlinarith only [he,hs,le]

theorem metric_upper (h : Accepted s n V) {x : Coord n} {C : ℝ}
    (hc : 0 ≤ C) (hx : ∀ i, |x i| ≤ C) :
    ‖factor (Guard.base n V.fwd) x‖ ≤ 4194304*C := by
  have e : ∑ i, x i • standard n i = x := by
    simpa only [standard,Pi.basisFun_equivFun,LinearEquiv.refl_apply] using
      (standard n).sum_equivFun x
  have h₁ (i : Fin n) : ‖x i • factor (Guard.base n V.fwd) (standard n i)‖ ≤ C * 2048 := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (hx i) (vector_bd h i) (norm_nonneg _) hc
  rw [← e,map_sum]
  simp only [map_smul]
  refine (norm_sum_le _ _).trans ((sum_bound h₁).trans ?_)
  rw [Fintype.card_fin]
  have hn : (n:ℝ) ≤ 2048 := by exact_mod_cast h.size
  linarith only [mul_le_mul_of_nonneg_right hn hc]

theorem metric_lower (h : Accepted s n V) (x : Coord n) (i : Fin n) :
    |x i| ≤ 2 * ‖factor (Guard.base n V.fwd) x‖ := by
  have hs := single_le_sum (s:=univ) (f:=fun j => (x j)^2)
    (fun j _ => sq_nonneg _) (mem_univ i)
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  nlinarith only [h.lower x,hs,sq_nonneg ‖factor (Guard.base n V.fwd) x‖]

theorem decay_step (h : Accepted s n V) (x : Coord n) :
    81 * ‖factor (Guard.base n V.fwd) (x ᵥ* s.trans n false)‖ ≤
      80 * ‖factor (Guard.base n V.fwd) x‖ := by
  have a := unit_shift (D := entries (standard n) (balance s (Guard.base n V.fwd)))
    h.test ((standard n).equivFun x)
  rw [entries_value] at a
  simp only [balance,LinearMap.sub_apply,LinearMap.add_apply,
    LinearMap.smul_apply,smul_eq_mul,energy_diag,act_mul] at a
  have hs := sum_nonneg (s:=univ) (f:=fun j => ((standard n).equivFun x j)^2)
    (fun _ _ => sq_nonneg _)
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith only [a,hs,sq_nonneg ‖factor (Guard.base n V.fwd) (x ᵥ* s.trans n true)‖]

theorem inverse_bd (h : Accepted s n V) {x : Coord n} {C : ℝ}
    (hc : 0 ≤ C) (hx : ∀ i, |(x - x ᵥ* s.trans n false) i| ≤ C) (i : Fin n) :
    |x i| ≤ 679477248*C := by
  have hb := metric_upper h hc hx
  rw [map_sub] at hb
  have hw := (norm_sub_norm_le _ _).trans hb
  linarith only [hw,decay_step h x,metric_lower h x i]

end
end Theory.KitaevCut.Inset.Machine.StrictRun
