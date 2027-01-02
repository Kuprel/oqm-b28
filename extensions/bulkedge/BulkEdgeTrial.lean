import BulkEdgeBound
import BulkField

/-! Joint boundary trial at an arbitrary value of the bulk density. -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
namespace Theory.KitaevBlock.BulkEdge
open Matrix ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev KitaevBound KitaevLimit
open Qubit (σx σy σz)
open Bulk Surface Closure Interference _root_.Theory.KitaevBlock.Tilt Set Filter KitaevPauli
open scoped ComplexOrder Topology MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {n m d i : ℕ} {α t : ℝ}
theorem pair_at_right (α : ℝ) (n : ℕ) :
    mean α (pairR n) = mean α (pairL 0) :=
  (mean_shift α (pair_move n)).trans (pair_const α n)

theorem triple_at_right (α : ℝ) (n : ℕ) :
    mean α (tripleR n) = triple α :=
  (mean_shift α (triple_move n)).trans (triple_const α n)

theorem z_at_right (α : ℝ) (n : ℕ) :
    mean α (zR n) = mean α (front σz (1 : Register 1)) := by
  rw [zR,mean_back,mean_shift α (z_move (n+1)),zL,z_const]

theorem pair_z (α : ℝ) (n : ℕ) :
    mean α (pairR (n+1) + zL (n+2)) = Bulk.pair α := by
  rw [map_add,pair_at_right,zL,z_const,Bulk.pair,add_comm (mean α (pairL 0))]

theorem z_pair (α : ℝ) (n : ℕ) :
    mean α (pairL (n+1) + zR n) = Bulk.pair α := by
  rw [map_add,pair_const,z_at_right,Bulk.pair,add_comm (mean α (pairL 0))]

theorem open_exact (ha : α ∈ Icc (0:ℝ) (1/2)) (n : ℕ) :
    mean α (block (n+2) α * block (n+2) α) =
      2*((n:ℝ)+1)*densityE α + α^2 + 2*(1-α)*field α := by
  change mean α (lineSq (n+2) α) = _
  rw [open_value (n+1) ha,base,field,Nat.cast_succ]
  ring

theorem pair_exact (ha : α ∈ Icc (0:ℝ) (1/2)) :
    -4*α*(1-α)*Bulk.pair α - 8*α^2*triple α =
    -8*densityE α + 4*α^2 + 4*(1-α)*field α := by
  have h := interaction 0 ha
  rw [formula] at h
  unfold field
  linear_combination -4*h

theorem mixed_bound (ha : α ∈ Icc (0:ℝ) (1/2)) (n : ℕ) :
    mean α (mixed (n+1) α) ≤ 32*α*Real.sqrt (densityE α) +
      4*(1-3*α)^2 - 4*(1-3*α)*field α := by
  have u := control_bound ha n
  rw [Interference.control,add_assoc (1+1),map_add,map_smul,smul_eq_mul,map_add,z_pair,
      map_add,mean_one] at u
  unfold field
  linarith only [u]

theorem joint_value (ha : α ∈ Icc (0:ℝ) (1/2)) {E : ℝ}
    (hg : ground (n+4) α E) (t : ℝ) :
    0 ≤ (1+2*t^2)*(2*((n:ℝ)+2)*densityE α + 2*α^2 + 2*(1-α)*field α - 2*E) +
      t^2*(-8*densityE α + 4*α^2 + 4*(1-α)*field α + mean α (mixed (n+1) α)) -
      α*t*(4*(1-α) + 4*field α) := by
  have u := mean_mono α (joint (n := n+1) hg t)
  simp only [map_zero,map_sub,map_add,map_smul,mean_one,smul_eq_mul,mul_one,
    open_exact ha, pair_at_right,zL,z_const α (n+2),triple_at_right,triple_const,
    z_at_right,pair_const,Nat.cast_add,Nat.cast_one] at u
  have v := pair_exact ha
  unfold field Bulk.pair at u v ⊢
  linarith only [u,congrArg (fun x : ℝ => t^2*x) v]

def slope (h t : ℝ) := (1+2*t^2)*(1-h) + 4*h*t^2 - 2*h*t

theorem finite (ha : α ∈ Icc (0:ℝ) (1/2)) {E : ℝ}
    (hg : ground (n+4) α E) (t : ℝ) :
    (1+2*t^2)*(E - ((n:ℝ)+2)*densityE α) ≤
      numerator α t + slope α t * field α + 16*α*t^2*Real.sqrt (densityE α)
        - 4*t^2*densityE α := by
  have u := joint_value ha hg t
  have v := mul_le_mul_of_nonneg_left (mixed_bound ha n) (sq_nonneg t)
  unfold numerator slope Interference.cost
  linarith only [u,v]

end
end Theory.KitaevBlock.BulkEdge
