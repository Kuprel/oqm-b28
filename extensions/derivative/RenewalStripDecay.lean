import RenewalRealDerivative

/-!
# Decay of all matching columns

The matching columns for the derivative are the empty word, the
one-bit word, the geometric strip and the product of the latter
two. The strip has exactly one nonzero coefficient per length.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Matrix Galerkin Transfer
noncomputable section

variable {r : ℝ}

theorem strip_mass (hr : 0 < r) (n : ℕ) :
    mass n (zeroStrip r) = (r⁻¹ ^ 2) ^ n := by
  induction n with
  | zero => simp [mass_zero,zeroStrip]
  | succ n ih =>
    have hz : mass n 0 = 0 := by simp [mass,layer]
    rw [mass_succ,strip_bit,strip_high,hz,add_zero,← size_sq,size_smul,
      abs_of_pos (inv_pos.mpr hr),mul_pow,size_sq,ih,pow_succ (r⁻¹ ^ 2) n,_root_.mul_comm]

theorem strip_fast (hr : 1 < r) : Fast (zeroStrip r) := by
  have h0 : 0 < r := by linarith
  obtain ⟨s,hs,hsr⟩ := exists_between hr
  have h1 : 0 < s := by linarith
  have hc : (s * r⁻¹)^2 < 1 := by
    rw [← div_eq_mul_inv]
    nlinarith [(div_lt_one h0).mpr hsr,div_pos h1 h0]
  refine ⟨s,hs,?_⟩
  have ht := summable_geometric_of_lt_one (sq_nonneg (s * r⁻¹)) hc
  refine ht.congr (fun n => ?_)
  rw [mul_pow,mul_pow,mul_pow,size_sq,strip_mass h0,← pow_mul,← pow_mul s]
  rw [Nat.mul_comm 2 n]

theorem y_fast : Fast y := (stop_letter [true]).fast

theorem left_input_fast (hr : 1 < r) (e : ℝ) (V : Series) (i : Fin 4) :
    Fast (leftList e r V i).input := by
  fin_cases i
  · exact (strip_fast hr).cat y_fast
  · exact strip_fast hr
  · exact margin_empty
  · exact margin_empty

theorem right_input_fast (hr : 1 < r) (e : ℝ) (V : Series) (i : Fin 7) :
    Fast (rightList e r V i).input := by
  fin_cases i
  · exact y_fast
  · exact (strip_fast hr).cat y_fast
  · exact margin_empty
  · exact margin_empty
  · exact margin_empty
  · exact y_fast
  · exact strip_fast hr

end
end Theory.KitaevCut.Renewal.Ends
