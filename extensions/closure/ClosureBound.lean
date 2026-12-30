import ClosureMix
import ClosureCost

/-!
# A variational upper bound on the periodic energy at zero density

The same two trial matrices work on every ring of at least three sites.
No limiting state, gap estimate or uniqueness assumption is needed.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevBlock.Closure
open Surface KitaevPauli Set
open Matrix ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev KitaevBound KitaevLimit
open Qubit (σx σy σz)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {n : ℕ} {α : ℝ}


theorem variational_aux (ha : α ∈ Icc 0 (1/2:ℝ)) (hz : densityE α = 0)
    {E : ℝ} (hg : ground (n+3) α E) (t : ℝ) :
    (1+t^2)*(E-α^2) ≤ α^2*t^2 - α*(1-α)*t := by
  obtain ⟨p,m⟩ := both_signs hg
  have l := trial (link_sq n) (turn_star n) (turn_sq n)
    (turn_cost n α) (mix_turn n α) p m t
  have r := trial (link_sq n) (by rw [zLast,back_star,conjTranspose_one,sz_herm])
    (by rw [zLast,back_mul,one_mul,sz_sq,back_one]) (last_cost n α) (mix_last n α) p m t
  have c := (((block_cancel n α).scale (2*(1+t^2))).add
    ((cubic_cancel n α).scale (-4*α*t^2))).add ((linear_cancel n α).scale (-4*α*t))
  have u : 0 ≤ 4*((1+t^2)*(α^2-E)+α^2*t^2-α*(1-α)*t) := by
    apply c.nonneg ha hz
    convert add_nonneg l r using 1
    module
  linarith

theorem variational (ha : α ∈ Icc 0 (1/2:ℝ)) (hz : densityE α = 0)
    {N : ℕ} [NeZero N] (hN : 3 ≤ N) {E : ℝ} (hg : ground N α E) (t : ℝ) :
    E ≤ α^2 + (α^2*t^2 - α*(1-α)*t)/(1+t^2) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity : 0 < 1+t^2),mul_comm]
  exact variational_aux ha hz hg t

theorem optimized (ha : α ∈ Icc 0 (1/2:ℝ)) (hz : densityE α = 0)
    {N : ℕ} [NeZero N] (hN : 3 ≤ N) {E : ℝ} (hg : ground N α E) :
    E ≤ α*(3*α - Real.sqrt (α^2+(1-α)^2))/2 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hN
  let s := Real.sqrt (α^2+(1-α)^2)
  have he : s^2 = α^2+(1-α)^2 := Real.sq_sqrt (by positivity)
  have hp : 0 < 1-α := by linarith [ha.2]
  have t := variational_aux ha hz hg ((s-α)/(1-α))
  field_simp at t
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (1-α)^2+(s-α)^2)
  change _ ≤ _ * (α*(3*α - s)/2)
  linear_combination t + (α*(s-α)/2) * he

end
end Theory.KitaevBlock.Closure
