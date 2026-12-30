import SurfacePad

/-!
# The end observables in the block anticommutator

The first cubic term is omitted from the witness. This leaves two
translated pairs and two translated triples in the boundary correction.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Theory.KitaevBlock.Surface
open Matrix ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev KitaevBound KitaevLimit
open Qubit (σx σz)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {n : ℕ} {α : ℝ}

theorem bracket_swap (A B : Register n) : bracket A B = bracket B A := add_comm _ _

theorem head_pair (n : ℕ) :
    bracket (front 1 (head n)) (head (n+1)) = (2:ℝ) • pairL n := by
  rw [bracket,show head (n+1) = front σx (1 : Register (n+1)) from rfl,front_mul,front_mul,one_mul,mul_one,one_mul,mul_one,
    two_smul,pairL]

theorem head_bracket (n : ℕ) (α : ℝ) : bracket (block (n+1) α) (head (n+1)) =
    (2*(1-α)) • (1 : Register (n+2)) + (2*α) • pairL n := by
  rw [block_front,bracket_add,bracket_add,bracket_scale,bracket_scale,head_pair,
    bracket_swap (front σz _),head_anti,add_zero,bracket,head_sq]
  module

theorem core_head (n : ℕ) (α : ℝ) : bracket (head (n+1)) (testCore n α) =
    (2*(1-α)) • (1 : Register (n+2)) := by
  rw [bracket_swap,testCore,bracket_add,bracket_scale,bracket_swap (front σz _),
    head_anti,add_zero,bracket,head_sq]
  module

theorem core_prior (n : ℕ) (α : ℝ) : bracket (prior (n+1)) (testCore n α) =
    front 1 (bracket (prior n) (block n α)) := by
  have z : bracket (head (n+1)) (prior (n+1)) = 0 := by
    rw [prior_front,head_anti]
  rw [bracket_swap,testCore,bracket_add,bracket_scale,z,smul_zero,zero_add,prior_front,
    bracket,front_mul,front_mul,sz_sq,← front_add,← bracket,bracket_swap]

theorem near_term (n : ℕ) (α : ℝ) :
    bracket (block (n+2) α) (front 1 (head (n+1))) =
      (2*α) • (1 : Register (n+3)) +
      (2*(1-α)) • front σz (1 : Register (n+2)) +
      (2*(1-α)) • pairL (n+1) + (2*α) • tripleL n := by
  have h : bracket (front 1 (head (n+1))) (front 1 (head (n+1))) =
      (2:ℝ) • (1 : Register (n+3)) := by
    rw [bracket,front_mul,head_sq,one_mul,front_one,two_smul]
  have k : bracket (front σz (block (n+1) α)) (front 1 (head (n+1))) =
      front σz (bracket (block (n+1) α) (head (n+1))) := by
    simp only [bracket,front_mul,mul_one,one_mul,front_add]
  rw [block_front,bracket_add,bracket_add,bracket_scale,bracket_scale,
    bracket_swap (head _),head_pair,h,k,head_bracket,front_add,
    front_smul,front_smul,tripleL]
  module

theorem end_commute (n : ℕ) :
    parity (n+1) * prior n = back (1 : Register n) σz ∧
    prior n * parity (n+1) = back (1 : Register n) σz := by
  rw [prior,parity_back,back_mul,back_mul,parity_sq,one_mul,mul_one]
  exact ⟨rfl,rfl⟩

theorem far_term (n : ℕ) (α : ℝ) :
    back (bracket (prior (n+1)) (block (n+1) α)) σx =
      (2*(1-α)) • pairR (n+1) + (2*α) • tripleR n := by
  have h := odd_block n α
  unfold Odd at h
  rw [bracket_swap,block_back,bracket_add,bracket_add,bracket_scale,bracket_scale]
  simp only [show prior (n+1) = back (parity (n+1)) 1 from rfl,bracket,back_mul,one_mul,mul_one,h,back_neg,
    (end_commute n).1,(end_commute n).2,parity_sq,add_neg_cancel,zero_add,
    back_smul,back_add,pairR,tripleR]
  module

end
end Theory.KitaevBlock.Surface
