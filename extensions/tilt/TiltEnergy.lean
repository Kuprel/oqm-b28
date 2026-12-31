import TiltMatch
import Kitaev.Modulus

/-!
# A surface estimate at arbitrary nonnegative density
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

theorem comparison (n : ℕ) (ha : α ∈ Icc (0:ℝ) (1/2)) :
    scale n α * Real.sqrt (2*densityE (shifted n α)) ≤
      Real.sqrt (2*densityE α) + (1-α)/((n:ℝ)+1) := by
  have hp := scale_ge n ha.2
  have hs : 0 < scale n α := lt_of_lt_of_le zero_lt_one hp
  have he : scale n α * shifted n α = α := mul_div_cancel₀ _ hs.ne'
  rcases ha.1.eq_or_lt with h|h
  · have ht := (abs_le.mp (density_sqrt_compare ha (by norm_num : (1/2:ℝ) ∈ Icc 0 (1/2)))).2
    subst α
    rw [shifted,zero_div,scale]
    norm_num at ht ⊢
    nlinarith only [mul_le_mul_of_nonneg_right ht
      (show 0 ≤ ((n:ℝ)+1)⁻¹ by positivity)]
  have hh : 0 < shifted n α := div_pos h hs
  have ht := (abs_le.mp (density_sqrt_compare (shifted_mem n ha) ha)).2
  rw [abs_of_nonneg (sub_nonneg.mpr (show shifted n α ≤ α from div_le_self ha.1 hp))] at ht
  apply le_of_mul_le_mul_left _ hh
  have he' : α - shifted n α = shifted n α * ((1-α)/((n:ℝ)+1)) := by
    unfold scale at he
    linarith only [he]
  rw [← mul_assoc,mul_comm (shifted n α),he,mul_add,← he']
  linarith only [ht]

theorem scaled_energy (n : ℕ) (ha : α ∈ Icc (0:ℝ) (1/2)) :
    2*((n:ℝ)+1)*scale n α^2*densityE (shifted n α) ≤
      2*((n:ℝ)+1)*densityE α + 2*(1-α)*Real.sqrt (2*densityE α) +
        (1-α)^2/((n:ℝ)+1) := by
  have hp : 0 < scale n α := lt_of_lt_of_le zero_lt_one (scale_ge n ha.2)
  have hh := pow_le_pow_left₀ (by positivity) (comparison n ha) 2
  rw [mul_pow,Real.sq_sqrt (mul_nonneg (by norm_num) (density_nonneg (shifted_mem n ha)))] at hh
  have h1 := mul_le_mul_of_nonneg_left hh (show 0 ≤ (n:ℝ)+1 by positivity)
  rw [add_sq,Real.sq_sqrt (mul_nonneg (by norm_num) (density_nonneg ha))] at h1
  field_simp at h1 ⊢
  linarith only [h1]

theorem cut_bound (n : ℕ) (ha : α ∈ Icc (0:ℝ) (1/2)) :
    cutE α (n+3) ≤ ((n:ℝ)+1)*densityE α + α^2/2 +
      (1-α)*Real.sqrt (2*densityE α) := by
  linarith only [cut_shift n ha,scaled_energy n ha]

theorem ring_bound (n : ℕ) (ha : α ∈ Icc (0:ℝ) (1/2)) :
    ringE α n ≤ ((n:ℝ)+1)*densityE α + α^2 +
      (1-α)*Real.sqrt (2*densityE α) := by
  linarith only [(ring_bounds ha n).2,cut_bound n ha]

end
end Theory.KitaevBlock.Tilt
