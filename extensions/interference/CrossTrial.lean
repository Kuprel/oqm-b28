import ClosureBound

/-!
# Varying the trial matrix in the two signs of a link

We take the sum of two anticommuting variations before forming any square. The gain
is linear in the perturbation and the cost is quadratic.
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


variable {Q R S C D F : Register n} {E : ℝ}

/-- The change of the square and the mixed anticommutator are the
only two local identities needed in the variational step. -/
theorem joint_trial (hr : R*R = 1) (hS : Sᴴ = S) (hs : S*S = (2:ℝ) • 1)
    (hd : S*(Q*Q)*S = (2:ℝ) • (Q*Q) + D) (hf : bracket (bracket Q R) S = F)
    (hp : 0 ≤ (Q + α • R)*(Q + α • R) - (2*E) • 1)
    (hm : 0 ≤ (Q - α • R)*(Q - α • R) - (2*E) • 1) (t : ℝ) :
    0 ≤ (1+2*t^2) • (Q*Q + (α^2 - 2*E) • 1) + (t^2) • D - (α*t) • F := by
  have p : 0 ≤ Q*Q + (α^2 - 2*E) • 1 + α • bracket Q R := by
    convert hp using 1
    simp only [bracket,mul_add,add_mul,smul_mul_assoc,mul_smul_comm,hr]
    module
  have m : 0 ≤ Q*Q + (α^2 - 2*E) • 1 - α • bracket Q R := by
    convert hm using 1
    simp only [bracket,mul_sub,sub_mul,smul_mul_assoc,mul_smul_comm,hr]
    module
  have h := add_nonneg (congr_nonneg p (1 - t • S)) (congr_nonneg m (1 + t • S))
  have g := smul_nonneg (show (0:ℝ) ≤ 1/2 by norm_num) h
  rw [conjTranspose_sub,conjTranspose_add,conjTranspose_one,conjTranspose_smul,star_trivial,hS] at g
  convert g using 1
  rw [← hf,bracket]
  simp only [mul_add,mul_sub,add_mul,sub_mul,smul_mul_assoc,mul_smul_comm,
    one_mul,mul_one,hs,hd]
  module

end
end Theory.KitaevBlock.Interference
