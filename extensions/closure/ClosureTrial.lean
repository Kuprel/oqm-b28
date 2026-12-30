import SurfaceRing

/-!
# Varying the trial matrix in the two signs of a link

We average two congruences with opposite perturbations. The gain
is linear in the perturbation and the cost is quadratic.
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


variable {Q R S C D F : Register n} {E : ℝ}

theorem congr_nonneg {A : Register n} (ha : 0 ≤ A) (V : Register n) :
    0 ≤ Vᴴ * A * V := by
  rw [nonneg_iff_posSemidef] at ha ⊢
  exact ha.conjTranspose_mul_mul_same V

theorem negate_link (hc : Cᴴ = C) (hs : C*C = 1)
    (hq : C*Q = -(Q*C)) (hr : C*R = R*C)
    (h : 0 ≤ (Q + α • R)*(Q + α • R) - (2*E) • 1) :
    0 ≤ (Q - α • R)*(Q - α • R) - (2*E) • 1 := by
  have g : C*(Q + α • R) = -((Q - α • R)*C) := by
    rw [mul_add,hq,mul_smul_comm,hr,sub_mul,smul_mul_assoc]
    abel
  have k := congr_nonneg h C
  rwa [hc,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,mul_one,hs,← mul_assoc,g,
    neg_mul,mul_assoc,g,mul_neg,neg_neg,mul_assoc,mul_assoc,hs,mul_one] at k

/-- The change of the square and the mixed anticommutator are the
only two local identities needed in the variational step. -/
theorem trial (hr : R*R = 1) (hS : Sᴴ = S) (hs : S*S = 1)
    (hd : S*(Q*Q)*S = Q*Q + D) (hf : bracket (bracket Q R) S = F)
    (hp : 0 ≤ (Q + α • R)*(Q + α • R) - (2*E) • 1)
    (hm : 0 ≤ (Q - α • R)*(Q - α • R) - (2*E) • 1) (t : ℝ) :
    0 ≤ (1+t^2) • (Q*Q + (α^2 - 2*E) • 1) + (t^2) • D - (α*t) • F := by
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
end Theory.KitaevBlock.Closure
