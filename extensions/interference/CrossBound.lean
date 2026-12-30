import CrossJoint
import CrossEliminate

/-!
# A periodic energy inequality from interference of the two trial directions

The correction applies to every ring of at least four sites. A zero
of the infinite-volume density forces the same ceiling for all of them.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevBlock.Interference
open Closure Surface KitaevPauli Set
open Matrix ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev KitaevBound KitaevLimit
open Qubit (σx σy σz)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {n : ℕ} {α : ℝ}


def cost (α : ℝ) := α^2 + (1 - 3*α)^2

def ceiling (α : ℝ) :=
  α^2 + (cost α - Real.sqrt ((cost α)^2 + 2*(α*(1-α))^2))/2

theorem joint_aux (ha : α ∈ Icc 0 (1/2:ℝ)) (hz : densityE α = 0)
    {E : ℝ} (hg : ground (n+4) α E) (t : ℝ) :
    (1+2*t^2)*(E-α^2) ≤ 2*cost α*t^2 - 2*α*(1-α)*t := by
  have c := (((block_cancel (n+1) α).scale (1+2*t^2)).add
    ((cubic_cancel (n+1) α).scale (-4*α*t^2))).add
      ((linear_cancel (n+1) α).scale (-4*α*t-4*(1-3*α)*t^2))
  have u : 0 ≤ 2*((1+2*t^2)*(α^2-E)+2*cost α*t^2-2*α*(1-α)*t) := by
    apply eliminate ha hz c (test_ok _) (sq_nonneg t) (cross_control n α)
    convert joint (n := n+1) hg t using 1
    unfold cost control
    module
  linarith

theorem variational (ha : α ∈ Icc 0 (1/2:ℝ)) (hz : densityE α = 0)
    {N : ℕ} [NeZero N] (hN : 4 ≤ N) {E : ℝ} (hg : ground N α E) (t : ℝ) :
    E ≤ α^2 + (2*cost α*t^2 - 2*α*(1-α)*t)/(1+2*t^2) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity : 0 < 1+2*t^2),mul_comm]
  exact joint_aux ha hz hg t

theorem cost_pos (α : ℝ) : 0 < cost α := by
  unfold cost
  nlinarith [sq_nonneg (10*α-3)]

theorem optimized (ha : α ∈ Icc 0 (1/2:ℝ)) (hz : densityE α = 0)
    {N : ℕ} [NeZero N] (hN : 4 ≤ N) {E : ℝ} (hg : ground N α E) :
    E ≤ ceiling α := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hN
  let a := cost α
  let z := α*(1-α)
  let s := Real.sqrt (a^2 + 2*z^2)
  have he : s^2 = a^2 + 2*z^2 := Real.sq_sqrt (by positivity)
  have hp : 0 < a := cost_pos _
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have t := joint_aux ha hz hg (z/(a+s))
  rw [mul_assoc 2 α (1-α)] at t
  change (1+2*(z/(a+s))^2)*(E-α^2) ≤ 2*a*(z/(a+s))^2-2*z*(z/(a+s)) at t
  field_simp at t
  change E ≤ α^2+(a-s)/2
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (a+s)^2+2*z^2)
  linear_combination t + ((a+s)/2)*he

end
end Theory.KitaevBlock.Interference
