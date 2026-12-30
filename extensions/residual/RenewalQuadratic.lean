import RenewalStable

/-!
# Finite quadratic forms and normalization

A storage matrix may be indefinite before the stability argument.
Its negative part is controlled by the operator norm, without any
numerical estimate on that norm.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Machine
open Slots
noncomputable section

abbrev Vec (E : Type) := E × E × E × ℝ × ℝ × E

variable {E : Type}

def Slots.vec (z : Slots E) : Vec E :=
  (z.prefixRow, z.nextRow, z.splitRow, z.delayY, z.delayX, z.finalRow)

private theorem pair_sq {U V : Type} [NormedAddCommGroup U] [NormedAddCommGroup V]
    (u : U) (v : V) : ‖(u,v)‖^2 ≤ ‖u‖^2 + ‖v‖^2 := by
  rw [Prod.norm_mk]
  rcases le_total ‖u‖ ‖v‖ with h|h
  · rw [max_eq_right h]; exact le_add_of_nonneg_left (sq_nonneg _)
  · rw [max_eq_left h]; exact le_add_of_nonneg_right (sq_nonneg _)

variable [NormedAddCommGroup E]

theorem Slots.vec_bound (z : Slots E) : ‖z.vec‖^2 ≤ z.groupA+z.groupB+z.groupC := by
  unfold vec groupA groupB groupC
  have h := pair_sq z.prefixRow (z.nextRow,z.splitRow,z.delayY,z.delayX,z.finalRow)
  have j := pair_sq z.nextRow (z.splitRow,z.delayY,z.delayX,z.finalRow)
  have k := pair_sq z.splitRow (z.delayY,z.delayX,z.finalRow)
  have l := pair_sq z.delayY (z.delayX,z.finalRow)
  have m := pair_sq z.delayX z.finalRow
  simp only [Real.norm_eq_abs, sq_abs] at l m
  linarith

variable [NormedSpace ℝ E]

abbrev MatrixForm (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  Vec E →L[ℝ] Vec E →L[ℝ] ℝ

def quad (X : MatrixForm E) (z : Slots E) := X z.vec z.vec

theorem quad_below (X : MatrixForm E) : Model.Below (quad X) := by
  refine ⟨‖X‖, norm_nonneg X, fun z => ?_⟩
  have h := X.le_opNorm₂ z.vec z.vec
  rw [Real.norm_eq_abs, mul_assoc, ← sq] at h
  exact ((neg_le_abs _).trans h).trans (mul_le_mul_of_nonneg_left z.vec_bound (norm_nonneg X))

namespace Model

variable (M : Model E)

/-- The parity identities need only be tested on rows of a basis. -/
structure Symmetry (J : E →ₗ[ℝ] E) : Prop where
  start : J M.a = M.a
  stop : ∀ z, M.b (J z) = M.b z
  zero : ∀ z, M.T false (J z) = J (M.T false z)
  one : ∀ z, M.T true (J z) = -J (M.T true z)

variable {M} {J : E →ₗ[ℝ] E}

theorem Symmetry.read (h : M.Symmetry J) (z : E) (w : Word) :
    grade (M.read z M.b) w = M.read (J z) M.b w := by
  induction w generalizing z with
  | nil => rw [grade_nil, read_nil, read_nil, h.stop]
  | cons i w ih =>
    change tailAt i (grade (M.read z M.b)) w = tailAt i (M.read (J z) M.b) w
    cases i
    · rw [tailAt_grade0, read_head, read_head, h.zero, ih]
    · rw [tailAt_grade1, read_head, read_head, h.one, ← neg_one_smul ℝ (J (M.T true z)), read_smul,
        neg_one_smul, Pi.neg_apply, Pi.neg_apply, ih]

theorem Symmetry.even (h : M.Symmetry J) : grade M.W = M.W := by
  funext w
  rw [W,h.read,h.start]

end Model
end
end Theory.KitaevCut.Renewal.Machine
