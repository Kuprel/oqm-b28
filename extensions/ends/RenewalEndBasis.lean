import RenewalEndData

/-!
# Building each end from two finite transitions

Read the word from the free end. For the left column this uses reverse
physical order in the product of transition matrices. The right column
uses physical order.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Matrix
noncomputable section

structure Basis (I : Type) where
  initial : Matrix I Unit ℝ
  trans : Bool → Matrix I I ℝ
  read : Matrix Unit I ℝ
  tag : I → ℝ

namespace Basis

variable {I : Type} [Fintype I]

def run (b : Basis I) : Word → Matrix I Unit ℝ
  | [] => b.initial
  | c :: w => b.trans c * b.run w

def order (left : Bool) (w : Word) := if left then w.reverse else w

def col (b : Basis I) (left : Bool) (i : I) : Series :=
  fun w => b.run (order left w) i ()

structure Valid (b : Basis I) : Prop where
  start : b.read * b.initial = 1
  step (c : Bool) : b.read * b.trans c = 0
  first (i : I) : b.tag i * b.initial i () = b.initial i ()
  next (c : Bool) (i j : I) :
    b.tag i * b.trans c i j = sign [c] * b.tag j * b.trans c i j

variable {b : Basis I}

theorem Valid.read_run (h : b.Valid) (w : Word) :
    b.read * b.run w = empty w • (1 : Matrix Unit Unit ℝ) := by
  cases w with
  | nil => simp only [run,empty,one_smul,h.start]
  | cons c w =>
    rw [run,← Matrix.mul_assoc,h.step,Matrix.zero_mul,empty,zero_smul]

theorem Valid.read_col (h : b.Valid) (left : Bool) : Reads b.read (b.col left) := by
  funext i w
  have h0 := congrArg (fun a : Matrix Unit Unit ℝ => a i ()) (h.read_run (order left w))
  have he : empty (order left w) = empty w := by
    rw [← show letter [] = empty from rfl,letter_apply,letter_apply]
    cases left <;> cases w <;> simp [order]
  cases i
  simpa only [rows,col,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,he,
    Matrix.mul_apply,Matrix.smul_apply,Matrix.one_apply_eq,mul_one] using h0

theorem Valid.parity (h : b.Valid) (w : Word) (i : I) :
    b.tag i * b.run w i () = sign w * b.run w i () := by
  induction w generalizing i with
  | nil =>
    simp only [run,h.first,sign,one_mul]
  | cons c w ih =>
    have he : sign (c :: w) = sign [c] * sign w := sign_append [c] w
    simp only [run,Matrix.mul_apply,Finset.mul_sum,he]
    apply Finset.sum_congr rfl
    intro j _
    rw [← _root_.mul_assoc,h.next]
    calc
      _ = sign [c] * b.trans c i j * (b.tag j * b.run w j ()) := by ring
      _ = _ := by rw [ih]; ring

theorem Valid.pure (h : b.Valid) (left : Bool) (i : I) :
    Pure (b.tag i) (b.col left i) := by
  funext w
  have he : sign (order left w) = sign w := by
    cases left <;> simp [order,sign_reverse]
  simp only [grade,col,Pi.smul_apply,smul_eq_mul,h.parity,he]

end Basis
end
end Theory.KitaevCut.Renewal.Ends
