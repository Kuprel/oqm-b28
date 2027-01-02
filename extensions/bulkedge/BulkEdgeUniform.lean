import BulkEdgeTrial

/-! Uniform upper bounds with a square-root error away from a zero. -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
namespace Theory.KitaevBlock.BulkEdge
open Matrix ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev KitaevBound KitaevLimit
open Qubit (σx σy σz)
open Bulk Surface Closure Interference _root_.Theory.KitaevBlock.Tilt Set Filter KitaevPauli
open scoped ComplexOrder Topology MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {n m d i : ℕ} {α t : ℝ}
variable {x E k c : ℝ} {N : ℕ} [NeZero N]

theorem slope_nonneg (ha : α ∈ Icc (0:ℝ) (1/2)) (ht : t ∈ Icc (0:ℝ) (1/2)) :
    0 ≤ slope α t := by
  have u := mul_le_mul_of_nonneg_left ht.2 ha.1
  have v := mul_nonneg (sq_nonneg t) ha.1
  unfold slope
  linarith only [u,v,ha.2,sq_nonneg t]

theorem slope_le (h : 0.46 ≤ α) (ht : t ∈ Icc (0:ℝ) (1/2)) :
    slope α t ≤ slope 0.46 t := by
  have q : 0 ≤ 1 + 2*t*(1-t) := by
    have e := ht.1
    have f : 0 ≤ 1-t := by linarith only [ht.2]
    positivity
  unfold slope
  linarith only [mul_nonneg q (sub_nonneg.mpr h)]

theorem field_upper (ha : α ∈ Icc (0:ℝ) (1/2)) :
    field α ≤ 1.41422*Real.sqrt (densityE α) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (density_nonneg ha)]
  linarith only [bound ha,density_nonneg ha]

theorem loss (ha : α ∈ Icc (0:ℝ) (1/2)) (hl : 0.46 ≤ α) (hx : α ≤ x)
    (ht : t ∈ Icc (0:ℝ) (1/2))
    (hk : slope 0.46 t * 1.41422 + 16*x*t^2 ≤ k*(1+2*t^2)) :
    slope α t * field α + 16*α*t^2*Real.sqrt (densityE α) ≤
      (1+2*t^2)*k*Real.sqrt (densityE α) := by
  have s := Real.sqrt_nonneg (densityE α)
  have p := mul_le_mul_of_nonneg_left (field_upper ha) (slope_nonneg ha ht)
  have q := mul_le_mul_of_nonneg_right (slope_le hl ht)
    (show 0 ≤ 1.41422*Real.sqrt (densityE α) by positivity)
  have r := mul_le_mul_of_nonneg_right hx (mul_nonneg (sq_nonneg t) s)
  linarith only [p,q,r,mul_le_mul_of_nonneg_right hk s]

theorem upper (ha : α ∈ Icc (0.46:ℝ) (1/2)) (hx : α ≤ x)
    (ht : t ∈ Icc (0:ℝ) (1/2))
    (h₁ : 2*t^2 < c*(1+2*t^2)) (h₂ : numerator x t < c*(1+2*t^2))
    (hk : slope 0.46 t * 1.41422 + 16*x*t^2 ≤ k*(1+2*t^2))
    (hn : 4 ≤ N) (hg : ground N α E) :
    E < ((N:ℝ)-2)*densityE α + c + k*Real.sqrt (densityE α) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h : 0 < α := lt_of_lt_of_le (by norm_num) ha.1
  have hi : α ∈ Icc (0:ℝ) (1/2) := ⟨h.le,ha.2⟩
  have p := finite hi hg t
  have q := loss hi ha.1 hx ht hk
  have u := Interference.interpolate h hx ht.1 h₁ h₂
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 1+2*t^2)
  push_cast
  linarith only [p,q,u,mul_nonneg (sq_nonneg t) (density_nonneg hi)]

theorem uniform (ha : α ∈ Icc (0.46:ℝ) (1/2)) (hn : 4 ≤ N) (hg : ground N α E) :
    E < ((N:ℝ)-2)*densityE α + 0.193813783 + 0.985*Real.sqrt (densityE α) := by
  apply upper (t := 0.224745) ha ha.2 _ _ _ _ hn hg <;>
    norm_num [numerator,Interference.cost,slope]

end
end Theory.KitaevBlock.BulkEdge
