import TiltSquare

/-!
# Two sides of the finite ring error with the same allowance
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Theory.KitaevBlock.Tilt
open Matrix ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev KitaevBound KitaevLimit
open Qubit (σx σz)
open Surface Set Filter KitaevPauli
open scoped ComplexOrder Topology MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {m n d : ℕ} {a b l h c r s t u z α β : ℝ}

theorem sharp_test (hl : 0 < l) (hr : 0 ≤ r)
    (hh : ∀ t : ℝ, 0 ≤ t → t*a ≤ l*(t^2+r^2)) : a ≤ 2*l*r := by
  by_contra! h
  have hp : 0 < a := (show 0 ≤ 2*l*r by positivity).trans_lt h
  have he := hh (a/(2*l)) (by positivity)
  field_simp at he
  nlinarith only [he,pow_lt_pow_left₀ h (by positivity : 0 ≤ 2*l*r) (by decide : 2 ≠ 0)]

theorem ring_nonnegative (n : ℕ) (α : ℝ) : 0 ≤ ringE α n :=
  (ring_bottom α n).nonneg (energy_psd (charge_herm (by omega) α))

theorem charge_test (n : ℕ) (ha : α ∈ Icc (0:ℝ) (1/2))
    (he : ringE α n = ((n+3:ℕ):ℝ)*s) (ht : 0 ≤ t) :
    t*(2*(((n+3:ℕ):ℝ)*densityE α-ringE α n-α^2+2*s)) ≤ (1-α)*(t^2+2*s) := by
  have hc := (cut_bounds ha (by omega : n+3 ≠ 0)).2
  have hp : 0 < ((n+3:ℕ):ℝ) := by positivity
  have hb := reverse_aux n ha ht
  rw [he] at hb ⊢
  apply le_of_mul_le_mul_left _ hp
  linarith only [hb,mul_le_mul_of_nonneg_left hc (mul_nonneg ht hp.le)]

theorem ring_bottom_error (n : ℕ) (ha : α ∈ Icc (0:ℝ) (1/2)) :
    ((n+3:ℕ):ℝ)*densityE α - ringE α n ≤ α^2 +
      (1-α)*Real.sqrt (2*(ringE α n/((n+3:ℕ):ℝ))) - 2*(ringE α n/((n+3:ℕ):ℝ)) := by
  let e := ringE α n/((n+3:ℕ):ℝ)
  have he : ringE α n = ((n+3:ℕ):ℝ)*e := (mul_div_cancel₀ _ (by positivity)).symm
  have he0 : 0 ≤ e := div_nonneg (ring_nonnegative _ _) (by positivity)
  have hh := sharp_test (by linarith [ha.2] : 0 < 1-α) (Real.sqrt_nonneg (2*e))
    (a := 2*(((n+3:ℕ):ℝ)*densityE α-ringE α n-α^2+2*e))
    (fun t ht => by
      rw [Real.sq_sqrt (by positivity : 0 ≤ 2*e)]
      exact charge_test n ha he ht)
  change _ ≤ α^2 + (1-α)*Real.sqrt (2*e) - 2*e
  linarith only [hh]

theorem ring_bottom_allowance (n : ℕ) (ha : α ∈ Icc (0:ℝ) (1/2)) :
    ((n+3:ℕ):ℝ)*densityE α - ringE α n ≤ allowance α := by
  rcases le_total (((n+3:ℕ):ℝ)*densityE α) (ringE α n) with h|h
  · exact (sub_nonpos.mpr h).trans (allowance_nonneg ha)
  apply (ring_bottom_error n ha).trans
  apply loss_density ha (div_nonneg (ring_nonnegative _ _) (by positivity))
  exact (div_le_iff₀ (by positivity : 0 < ((n+3:ℕ):ℝ))).mpr (by rwa [mul_comm])

theorem ring_error_sharp (n : ℕ) (ha : α ∈ Icc (0:ℝ) (1/2)) :
    |ringE α n - ((n+3:ℕ):ℝ)*densityE α| ≤ allowance α :=
  abs_sub_le_iff.mpr ⟨ring_top n ha,ring_bottom_allowance n ha⟩

theorem quarter (n : ℕ) (ha : α ∈ Icc (0:ℝ) (1/2)) :
    |ringE α n - ((n+3:ℕ):ℝ)*densityE α| ≤ 1/4 :=
  (ring_error_sharp n ha).trans (allowance_le ha)

end
end Theory.KitaevBlock.Tilt
