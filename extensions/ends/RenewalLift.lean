import RenewalTreePoint
import Mathlib.Analysis.Matrix.Order

/-!
# Lifting two positive quadratic forms

The state associated with a middle word is rectangular. The left and
right forms act on its row and column indices, respectively.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Matrix
open scoped MatrixOrder
noncomputable section

variable {I J L R : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype R]

def box (P : Matrix I I ℝ) (Q : Matrix J J ℝ) (X : Matrix I J ℝ) : ℝ :=
  (Xᵀ * P * X * Q).trace

theorem box_nn {P : Matrix I I ℝ} {Q : Matrix J J ℝ}
    (hp : P.PosSemidef) (hq : Q.PosSemidef) (X : Matrix I J ℝ) :
    0 ≤ box P Q X := by
  classical
  obtain ⟨B,h⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hq.nonneg
  rw [box,h,← Matrix.mul_assoc, Matrix.trace_mul_comm]
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
    Matrix.mul_assoc] using
    ((hp.conjTranspose_mul_mul_same X).mul_mul_conjTranspose_same B).trace_nonneg

variable (P P' : Matrix I I ℝ) (Q Q' : Matrix J J ℝ) (X : Matrix I J ℝ)

@[simp] theorem box_zero : box P Q 0 = 0 := by simp [box]

theorem box_add_left :
    box (P+P') Q X = box P Q X + box P' Q X := by
  simp only [box, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]

theorem box_add_right :
    box P (Q+Q') X = box P Q X + box P Q' X := by
  simp only [box, Matrix.mul_add, Matrix.trace_add]

theorem box_sub_left :
    box (P-P') Q X = box P Q X - box P' Q X := by
  simp only [box, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub]

theorem box_sub_right :
    box P (Q-Q') X = box P Q X - box P Q' X := by
  simp only [box, Matrix.mul_sub, Matrix.trace_sub]

theorem box_scalar_left (a : ℝ) :
    box (a • P) Q X = a * box P Q X := by
  simp only [box, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

theorem box_scalar_right (a : ℝ) :
    box P (a • Q) X = a * box P Q X := by
  simp only [box, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

def pull (A : Matrix I L ℝ) (P : Matrix I I ℝ) : Matrix L L ℝ := Aᵀ * P * A

theorem box_pull (A : Matrix I L ℝ) (B : Matrix J R ℝ) (Y : Matrix L R ℝ) :
    box (pull A P) (pull B Q) Y = box P Q (A * Y * Bᵀ) := by
  unfold box pull
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm B]
  simp only [Matrix.mul_assoc]

/-- A storage test in the enlarged state space. The three maps evaluate
the current column and its two children on a common set of variables. -/
structure Ports (I L : Type) where
  root : Matrix I L ℝ
  child : Bool → Matrix I L ℝ

def test (a : Ports I L) (K D : Matrix I I ℝ) :=
  pull a.root (K-D) + pull (a.child false) D + pull (a.child true) D

end
end Theory.KitaevCut.Renewal.Ends
