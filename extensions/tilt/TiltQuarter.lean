import TiltEnergy

/-!
# A uniform one-sided error of one quarter in the total ring energy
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

def allowance (α : ℝ) :=
  if α ≤ 1/3 then α^2 + (1-α)^2/4 else α*(1-α)

theorem allowance_le (ha : α ∈ Icc (0:ℝ) (1/2)) : allowance α ≤ 1/4 := by
  unfold allowance
  split
  next h => nlinarith only [ha.1,mul_le_mul_of_nonneg_right h ha.1]
  next => nlinarith only [sq_nonneg (1-2*α)]

theorem allowance_nonneg (ha : α ∈ Icc (0:ℝ) (1/2)) : 0 ≤ allowance α := by
  unfold allowance
  split
  · positivity
  · exact mul_nonneg ha.1 (by linarith [ha.2])

theorem loss_le (ht : t ≤ 1-2*α) :
    α^2 + (1-α)*t - t^2 ≤ allowance α := by
  unfold allowance
  split
  next => nlinarith only [sq_nonneg (2*t-(1-α))]
  next h =>
    have hu : 0 ≤ α-t := by linarith only [h,ht]
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht) hu]

theorem loss_density (ha : α ∈ Icc (0:ℝ) (1/2)) {e : ℝ} (he : 0 ≤ e)
    (hs : e ≤ densityE α) :
    α^2 + (1-α)*Real.sqrt (2*e) - 2*e ≤ allowance α := by
  have hr : Real.sqrt (2*e) ≤ 1-2*α :=
    Real.sqrt_le_iff.mpr ⟨by linarith [ha.2],by linarith only [hs,density_upper ha]⟩
  have hl := loss_le hr
  rwa [Real.sq_sqrt (by positivity : 0 ≤ 2*e)] at hl

theorem ring_top (n : ℕ) (ha : α ∈ Icc (0:ℝ) (1/2)) :
    ringE α n - ((n+3:ℕ):ℝ)*densityE α ≤ allowance α := by
  push_cast
  linarith only [ring_bound n ha,loss_density ha (density_nonneg ha) le_rfl]

theorem ring_top_quarter (n : ℕ) (ha : α ∈ Icc (0:ℝ) (1/2)) :
    ringE α n ≤ ((n+3:ℕ):ℝ)*densityE α + 1/4 := by
  linarith only [ring_top n ha,allowance_le ha]

end
end Theory.KitaevBlock.Tilt
