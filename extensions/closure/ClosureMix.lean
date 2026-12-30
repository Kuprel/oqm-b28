import ClosureLink

/-! # The first variation for each trial operator -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevBlock.Closure
open Surface KitaevPauli Set
open Matrix ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev KitaevBound KitaevLimit
open Qubit (σx σy σz)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {n : ℕ} {α : ℝ}


theorem mix {Q R U : Register n} (hR : R*R = 1) (h : R*U = U*R)
    (k : R * bracket Q U = bracket Q U * R) :
    bracket (bracket Q R) (R*U) = (2:ℝ) • bracket Q U := by
  calc
    _ = (Q*R + R*Q)*(R*U) + U*R*(Q*R + R*Q) := by
      rw [bracket,bracket,h]
    _ = bracket Q U + R * bracket Q U * R := by
      rw [add_mul,mul_add,← mul_assoc (Q*R),mul_assoc Q R R,hR,mul_one,
        show R*Q*(R*U) = R*Q*(U*R) by rw [h],
        show U*R*(Q*R) = R*U*(Q*R) by rw [h],
        show U*R*(R*Q) = U*Q by rw [← mul_assoc,mul_assoc U,hR,mul_one]]
      unfold bracket
      noncomm_ring
    _ = _ := by rw [k,mul_assoc,hR,mul_one,two_smul]

theorem link_pair (n : ℕ) : link n * pairL (n+1) = pairL (n+1) * link n := by
  rw [link,pair_left,back_mul,back_mul,one_mul,mul_one]
  rw [pairL,show head (n+1) = front σx (1 : Register (n+1)) from rfl,
    front_mul,front_mul,one_mul,mul_one]

theorem link_z (n : ℕ) : link n * zR n = zR n * link n := by
  rw [link,zR,zLast,head_back,back_mul,back_mul,one_mul,mul_one,back_mul,back_mul,
    one_mul,mul_one,one_mul]

theorem tail_bracket (n : ℕ) (α : ℝ) :
    bracket (block (n+2) α) (tailX n) =
      (2*(1-α)) • (1 : Register (n+3)) + (2*α) • zR n := by
  have h := odd_block (n+1) α
  unfold Surface.Odd at h
  rw [block_back,bracket_add,bracket_add,bracket_scale,bracket_scale]
  simp only [tailX,b,major_last,bracket,back_mul,one_mul,mul_one,h,back_neg,
    (end_commute (n+1)).1,(end_commute (n+1)).2,parity_sq,sx_sq,back_one,
    add_neg_cancel,zR,zLast]
  module

theorem mix_last (n : ℕ) (α : ℝ) :
    bracket (bracket (block (n+2) α) (link n)) (zLast (n+2)) =
    (4*(1-α)) • (1 : Register (n+3)) + (4*α) • pairL (n+1) := by
  have h : link n * bracket (block (n+2) α) (head (n+2)) =
      bracket (block (n+2) α) (head (n+2)) * link n := by
    rw [head_bracket,mul_add,add_mul,mul_smul_comm,mul_smul_comm,smul_mul_assoc,
      smul_mul_assoc,one_mul,mul_one,link_pair]
  rw [← (link_head n).1,mix (link_sq n) ((link_head n).1.trans (link_head n).2.symm) h,
    head_bracket]
  module

theorem mix_turn (n : ℕ) (α : ℝ) :
    bracket (bracket (block (n+2) α) (link n)) (turn n) =
    (4*(1-α)) • (1 : Register (n+3)) + (4*α) • zR n := by
  have h : link n * bracket (block (n+2) α) (tailX n) =
      bracket (block (n+2) α) (tailX n) * link n := by
    rw [tail_bracket,mul_add,add_mul,mul_smul_comm,mul_smul_comm,smul_mul_assoc,
      smul_mul_assoc,one_mul,mul_one,link_z]
  rw [turn,mix (link_sq n) (tailX_comm n).symm h,tail_bracket]
  module

end
end Theory.KitaevBlock.Closure
