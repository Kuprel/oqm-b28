import BulkEdgeUniform

/-! Rational upper bounds through the certified coupling, 0.47 and the final zero interval. -/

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

theorem early (ha : α ∈ Icc (0.46:ℝ) 0.464) (hn : 4 ≤ N) (hg : ground N α E) :
    E < ((N:ℝ)-2)*densityE α + 0.144904052 + 1.139*Real.sqrt (densityE α) := by
  apply upper (t := 0.283035) ⟨ha.1,ha.2.trans (by norm_num)⟩ ha.2 _ _ _ _ hn hg <;>
    norm_num [numerator,Interference.cost,slope]

theorem middle (ha : α ∈ Icc (0.46:ℝ) 0.467) (hn : 4 ≤ N) (hg : ground N α E) :
    E < ((N:ℝ)-2)*densityE α + 0.148946006 + 1.125*Real.sqrt (densityE α) := by
  apply upper (t := 0.277782) ⟨ha.1,ha.2.trans (by norm_num)⟩ ha.2 _ _ _ _ hn hg <;>
    norm_num [numerator,Interference.cost,slope]

theorem certified (ha : α ∈ Icc (0.46:ℝ) (100000/212943)) (hn : 4 ≤ N) (hg : ground N α E) :
    E < ((N:ℝ)-2)*densityE α + 0.152468363 + 1.112*Real.sqrt (densityE α) := by
  apply upper (t := 0.2732675) ⟨ha.1,ha.2.trans (by norm_num)⟩ ha.2 _ _ _ _ hn hg <;>
    norm_num [numerator,Interference.cost,slope]

theorem target (ha : α ∈ Icc (0.46:ℝ) 0.47) (hn : 4 ≤ N) (hg : ground N α E) :
    E < ((N:ℝ)-2)*densityE α + 0.15299639 + 1.11*Real.sqrt (densityE α) := by
  apply upper (t := 0.272596) ⟨ha.1,ha.2.trans (by norm_num)⟩ ha.2 _ _ _ _ hn hg <;>
    norm_num [numerator,Interference.cost,slope]

theorem later (ha : α ∈ Icc (0.46:ℝ) (8000/16801)) (hn : 4 ≤ N) (hg : ground N α E) :
    E < ((N:ℝ)-2)*densityE α + 0.161339073 + 1.082*Real.sqrt (densityE α) := by
  apply upper (t := 0.262161) ⟨ha.1,ha.2.trans (by norm_num)⟩ ha.2 _ _ _ _ hn hg <;>
    norm_num [numerator,Interference.cost,slope]

omit [NeZero N] in
theorem height (hn : 4 ≤ N) (c k : ℝ) (hk : 0 ≤ k)
    (h : E < ((N:ℝ)-2)*densityE α + c + k*Real.sqrt (densityE α))
    {u : ℝ} (hu : 0 ≤ u) (hs : densityE α ≤ u^2) :
    E < ((N:ℝ)-2)*u^2 + c + k*u := by
  have hN : (4:ℝ) ≤ N := by exact_mod_cast hn
  have hr := (Real.sqrt_le_sqrt hs).trans_eq (Real.sqrt_sq hu)
  linarith only [h,mul_le_mul_of_nonneg_left hr hk,
    mul_le_mul_of_nonneg_left hs (show 0 ≤ (N:ℝ)-2 by linarith only [hN])]

theorem lower_test (ha : α ∈ Icc (0.46:ℝ) 0.47) (hn : 4 ≤ N) (hg : ground N α E)
    {u : ℝ} (hu : 0 ≤ u)
    (h : ((N:ℝ)-2)*u^2 + 0.15299639 + 1.11*u ≤ E) : u^2 < densityE α := by
  by_contra! hs
  exact h.not_gt (height hn _ _ (by norm_num : (0:ℝ) ≤ 1.11) (target ha hn hg) hu hs)

omit [NeZero N] in
theorem upper_503 (hN : 503 ≤ N) {H s v : ℝ} (hs : s ≤ v)
    (hv : 501*s + H ≤ 503*v)
    (h : E < ((N:ℝ)-2)*s + H) : E/N < v := by
  have hn : (503:ℝ) ≤ N := by exact_mod_cast hN
  rw [div_lt_iff₀ (by linarith only [hn] : (0:ℝ) < N)]
  linarith only [h,hv,mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hn)]

end
end Theory.KitaevBlock.BulkEdge
