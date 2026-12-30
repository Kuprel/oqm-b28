import ClosureLink

/-!
# The exact quadratic cost of the two variations

Each conjugation reverses precisely one pair of end terms in the open charge.
The square consequently changes by a local anticommutator.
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


theorem square_conj {S : Register n} (hs : S*S = 1) (Q : Register n) :
    S*(Q*Q)*S = (S*Q*S)*(S*Q*S) := by
  rw [mul_assoc (S*Q) S (S*Q*S),← mul_assoc S (S*Q),← mul_assoc S S,hs,one_mul]
  simp only [mul_assoc]

theorem flip_square {S Q A B : Register n} (hs : S*S = 1)
    (h : Q = A+B) (k : S*Q*S = A-B) :
    S*(Q*Q)*S = Q*Q - (2:ℝ) • bracket A B := by
  rw [square_conj hs,k,h,two_smul,bracket]
  noncomm_ring

def leftPart (n : ℕ) (α : ℝ) :=
  (1-α) • head (n+2) + α • front 1 (head (n+1))

def rightPart (n : ℕ) (α : ℝ) :=
  α • back (prior (n+1)) σx + (1-α) • back (parity (n+2)) σx

theorem left_flip (n : ℕ) (α : ℝ) :
    head (n+2) * block (n+2) α * head (n+2) =
    leftPart n α - front σz (block (n+1) α) := by
  have c : head (n+2) * front 1 (head (n+1)) = front 1 (head (n+1)) * head (n+2) := by
    rw [show head (n+2) = front σx (1 : Register (n+2)) from rfl,
      front_mul,front_mul,one_mul,mul_one,mul_one,one_mul]
  have a : head (n+2) * front σz (block (n+1) α) =
      -(front σz (block (n+1) α) * head (n+2)) :=
    eq_neg_of_add_eq_zero_left (head_anti _)
  rw [block_front,leftPart]
  simp only [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,c,a,neg_mul,
    mul_assoc,head_sq,one_mul,mul_one,sub_eq_add_neg]

theorem right_flip (n : ℕ) (α : ℝ) :
    zLast (n+2) * block (n+2) α * zLast (n+2) =
    back (block (n+1) α) 1 - rightPart n α := by
  rw [block_back,rightPart,zLast]
  simp only [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,back_mul,one_mul,mul_one,
    sz_sq,show σz * σx * σz = -σx by rw [mul_assoc,sx_sz,mul_neg,← mul_assoc,sz_sq,one_mul],neg_back,smul_neg,sub_eq_add_neg,neg_add,add_assoc]

theorem left_bracket (n : ℕ) (α : ℝ) :
    bracket (leftPart n α) (front σz (block (n+1) α)) =
    (2*α*(1-α)) • zL (n+2) + (2*α^2) • tripleL n := by
  have h : bracket (front 1 (head (n+1))) (front σz (block (n+1) α)) =
      front σz (bracket (block (n+1) α) (head (n+1))) := by
    rw [bracket_swap]
    simp only [bracket,front_mul,one_mul,mul_one,front_add]
  rw [leftPart,bracket_add,bracket_scale,bracket_scale,head_anti,smul_zero,zero_add,h,
    head_bracket,front_add,front_smul,front_smul,zL,tripleL]
  module

theorem right_bracket (n : ℕ) (α : ℝ) :
    bracket (back (block (n+1) α) 1) (rightPart n α) =
    (2*α*(1-α)) • pairR (n+1) + (2*α^2) • tripleR n := by
  have h := odd_block (n+1) α
  unfold Surface.Odd at h
  have a : bracket (back (parity (n+2)) σx) (back (block (n+1) α) 1) = 0 := by
    apply bracket_zero
    rw [back_mul,back_mul,mul_one,one_mul,h,back_neg]
  have t : bracket (back (prior (n+1)) σx) (back (block (n+1) α) 1) =
      back (bracket (prior (n+1)) (block (n+1) α)) σx := by
    simp only [bracket,back_mul,one_mul,mul_one,back_add]
  rw [bracket_swap,rightPart,bracket_add,bracket_scale,bracket_scale,a,t,far_term]
  module

theorem turn_charge (n : ℕ) (α : ℝ) :
    turn n * block (n+2) α * turn n = -(head (n+2) * block (n+2) α * head (n+2)) := by
  have a : head (n+2)*turn n*block (n+2) α = -(block (n+2) α*(head (n+2)*turn n)) := by
    rw [turn_product,smul_mul_assoc,tailY_anti,mul_smul_comm,smul_neg]
  calc
    _ = head (n+2) * (head (n+2)*turn n*block (n+2) α) * turn n := by
      rw [← mul_assoc,← mul_assoc,head_sq,one_mul]
    _ = _ := by
      rw [a]
      simp only [neg_mul,mul_neg,mul_assoc,turn_sq,mul_one]

theorem turn_cost (n : ℕ) (α : ℝ) :
    turn n * (block (n+2) α * block (n+2) α) * turn n =
    block (n+2) α * block (n+2) α +
      ((-4*α*(1-α)) • zL (n+2) + (-4*α^2) • tripleL n) := by
  have b : block (n+2) α = leftPart n α + front σz (block (n+1) α) := block_front _ _
  rw [square_conj (turn_sq n),turn_charge,neg_mul_neg,← square_conj (head_sq _),
    flip_square (head_sq _) b (left_flip n α),left_bracket]
  module

theorem last_cost (n : ℕ) (α : ℝ) :
    zLast (n+2) * (block (n+2) α * block (n+2) α) * zLast (n+2) =
    block (n+2) α * block (n+2) α +
      ((-4*α*(1-α)) • pairR (n+1) + (-4*α^2) • tripleR n) := by
  have h : zLast (n+2)*zLast (n+2) = 1 := by rw [zLast,back_mul,one_mul,sz_sq,back_one]
  have b : block (n+2) α = back (block (n+1) α) 1 + rightPart n α := by
    rw [block_back,rightPart,add_assoc (back _ _)]
  rw [flip_square h b (right_flip n α),right_bracket]
  module

end
end Theory.KitaevBlock.Closure
