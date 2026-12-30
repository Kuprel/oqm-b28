import SurfaceMove

/-! # Extending an odd operator by one site at each end -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Theory.KitaevBlock.Surface
open Matrix ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev KitaevBound KitaevLimit
open Qubit (σx σz)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {n : ℕ} {α : ℝ}

def Odd (A : Register n) := parity n * A = -(A * parity n)

theorem odd_block (n : ℕ) (α : ℝ) : Odd (block n α) := by
  rw [Odd, block, mul_add, add_mul, parity_line, mul_smul_comm, smul_mul_assoc,
    b, parity_odd _ _ sx_sz, smul_neg, neg_add]

theorem odd_head (n : ℕ) : Odd (head n) := by
  rw [Odd,parity_front,head,front_mul,front_mul,one_mul,mul_one,sx_sz,neg_front,neg_neg]

theorem head_star (n : ℕ) : (head n)ᴴ = head n := by
  rw [head,front_star,conjTranspose_one,sx_herm]

theorem head_sq (n : ℕ) : head n * head n = 1 := by
  rw [head,front_mul,sx_sq,one_mul,front_one]

theorem head_anti (A : Register n) :
    bracket (head n) (front σz A) = 0 := by
  apply bracket_zero
  rw [head,front_mul,front_mul,one_mul,mul_one,sx_sz,neg_front]

def pad (A : Register (n+1)) := front σz (back A 1)
def inside (A : Register (n+1)) := front 1 (back A 1)

theorem pad_ok {A : Register (n+1)} (hs : Aᴴ = A) (ho : Odd A) :
    Admissible (pad A) := by
  have e := ho
  unfold Odd at e
  constructor
  · rw [pad,front_star,sz_herm,back_star,hs,conjTranspose_one]
  · rw [pad,parity_front,parity_back,front_mul,front_mul,back_mul,back_mul,
      mul_one,one_mul,e,back_neg,front_neg]
  · rw [pad,head,front_mul,front_mul,one_mul,mul_one,sx_sz,neg_front]
  · rw [pad,front_back,prior,back_mul,back_mul,parity_front,front_mul,front_mul,
      e,front_neg,back_neg]

theorem pad_right {A : Register (n+1)} (ho : Odd A) (α : ℝ) :
    bracket (block (n+1) α) (back A 1) =
      back (bracket (block n α) A) 1 + α • back (bracket (prior n) A) σx := by
  unfold Odd at ho
  rw [block_back,bracket_add,bracket_add,bracket_scale,bracket_scale]
  simp only [bracket,back_mul,one_mul,mul_one,ho,back_neg,neg_add_cancel,smul_zero,
    add_zero,back_add]

theorem pad_bracket {A : Register (n+1)} (ho : Odd A) (α : ℝ) :
    bracket (block (n+2) α) (pad A) =
      inside (bracket (block n α) A) +
      α • front σz (back (bracket (head n) A) 1) +
      α • front 1 (back (bracket (prior n) A) σx) := by
  have h : bracket (front 1 (head (n+1))) (pad A) = front σz (back (bracket (head n) A) 1) := by
    simp only [pad,bracket,head_back n,front_mul,one_mul,mul_one,back_mul,back_add,front_add]
  have k : bracket (front σz (block (n+1) α)) (pad A) =
      front 1 (bracket (block (n+1) α) (back A 1)) := by
    simp only [pad,bracket,front_mul,sz_sq,front_add]
  rw [block_front,bracket_add,bracket_add,bracket_scale,bracket_scale,h,k,pad_right ho,
    front_add,front_smul,inside,pad,head_anti,smul_zero,zero_add]
  abel

def testCore (n : ℕ) (α : ℝ) :=
  (1-α) • head (n+1) + front σz (block n α)

theorem core_sub (n : ℕ) (α : ℝ) : testCore n α =
    block (n+1) α - α • front 1 (head n) := by
  rw [testCore,block_front]
  abel

theorem core_odd (n : ℕ) (α : ℝ) : Odd (testCore n α) := by
  have b := odd_block (n+1) α
  have h := odd_head n
  unfold Odd at b h ⊢
  rw [core_sub,mul_sub,sub_mul,b,mul_smul_comm,smul_mul_assoc,parity_front,
    front_mul,front_mul,mul_one,one_mul,h,front_neg,smul_neg]
  abel

theorem core_ok (n : ℕ) (α : ℝ) : Admissible (pad (testCore n α)) := by
  apply pad_ok _ (core_odd n α)
  rw [testCore,conjTranspose_add,conjTranspose_smul,star_trivial,head_star,
    front_star,sz_herm,block_herm]

end
end Theory.KitaevBlock.Surface
