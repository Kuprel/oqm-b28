import CrossPositive
import CrossWitness

/-! # Control of the off-diagonal term by an admissible anticommutator -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevBlock.Interference
open Closure Surface KitaevPauli Set
open Matrix ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev KitaevBound KitaevLimit
open Qubit (σx σy σz)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {n : ℕ} {α : ℝ}


def mixed (n : ℕ) (α : ℝ) :=
  crossTerm (block (n+2) α) (head (n+2)) (tailX n)

def control (n : ℕ) (α : ℝ) :=
  mixed n α + (4*α*(1-3*α)) • (1 + 1 + pairL (n+1) + zR n)

theorem test_value (n : ℕ) (α : ℝ) :
    (2*α) • bracket (block (n+3) α) (test (n+1)) =
      mixed (n+1) α + (4*α*(1-α)) • (1 + 1 + pairL (n+2) + zR (n+1)) +
      (4*α^2) • (pairL (n+2) + zR (n+1) + (2:ℝ) • (pairL (n+2) * zR (n+1))) :=
  cross_identity (ends_anti _) (end_disjoint n) (head_bracket _ α) (tail_bracket _ α)

theorem cross_control (n : ℕ) (α : ℝ) :
    0 ≤ (2*α) • bracket (block (n+5) α) (pad (test (n+1))) - inside (control (n+1) α) := by
  have p := inside_positive (proj_prod (pair_star _) (z_star _) (pair_sq _)
    (z_sq _) (end_disjoint n))
  have k := add_nonneg (add_nonneg (add_nonneg p p) (left_exterior (n+1))) (right_exterior (n+1))
  convert smul_nonneg (show 0 ≤ 4*α^2 by positivity) k using 1
  rw [pad_bracket (test_odd _),head_test,prior_test,smul_add,smul_add,
    inside,← front_smul,← back_smul,test_value]
  simp only [control,inside,mul_add,add_mul,mul_one,one_mul,back_add,back_smul,
    front_add,front_smul]
  module

end
end Theory.KitaevBlock.Interference
