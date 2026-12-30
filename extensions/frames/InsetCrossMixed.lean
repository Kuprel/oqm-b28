import InsetCrossBlock

/-!
# Projecting a mixed inverse onto an invariant list of columns

A mixed inverse uses a transposed transition at only one end. Project
that end on the input side and the other on the output side.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Theory.KitaevCut.Inset.Ends.Project
open Matrix Galerkin Transfer
open scoped Kronecker
noncomputable section

variable {I J X Y : Type}

theorem trans_tensor (P : Matrix I X ℝ) (N : Matrix J Y ℝ) :
    (P ⊗ₖ N)ᵀ = Pᵀ ⊗ₖ Nᵀ := rfl

variable [Fintype I] [Fintype J] [Fintype X] [Fintype Y]

structure Frame (a : Basis I) (u : Basis X) (P : Matrix I X ℝ) : Prop where
  initial : Pᵀ * a.initial = u.initial
  step : ∀ t, Pᵀ * a.trans t = u.trans t * Pᵀ
  tag : ∀ i x, P i x ≠ 0 → a.tag i = u.tag x

variable {a : Basis I} {b : Basis J} {u : Basis X} {v : Basis Y}
variable {P : Matrix I X ℝ} {N : Matrix J Y ℝ}

theorem Frame.transpose (p : Frame a u P) (t : Bool) :
    (a.trans t)ᵀ * P = P * (u.trans t)ᵀ := by
  simpa only [transpose_mul,transpose_transpose] using congrArg Matrix.transpose (p.step t)

omit [Fintype I] [Fintype J] in
theorem matched_eq (A : Bool → Matrix I I ℝ) (B : Bool → Matrix J J ℝ) :
    matched A B = A false ⊗ₖ B false + A true ⊗ₖ B true := rfl

variable [DecidableEq I] [DecidableEq J] [DecidableEq X] [DecidableEq Y]

theorem commute {M A : Matrix I I ℝ} {H B : Matrix J J ℝ} {C : Matrix I J ℝ}
    (ha : Resolves M A) (hb : Resolves H B) (hc : M * C = C * H) :
    A * C = C * B := by
  have e : (1-M) * C = C * (1-H) := by
    rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,hc]
  have g : (1-H) * B = 1 := mul_eq_one_comm.mp hb
  have x : A * (1-M) = 1 := ha
  calc
    A * C = A * (C * ((1-H) * B)) := by rw [g, Matrix.mul_one]
    _ = C * B := by rw [← Matrix.mul_assoc C, ← e, ← Matrix.mul_assoc A,
      ← Matrix.mul_assoc A, x, Matrix.one_mul]

omit [DecidableEq I] [DecidableEq X] in
theorem left (p : Frame a u P) (b : Basis J) :
    mixedStep a b * (P ⊗ₖ (1 : Matrix J J ℝ)) =
      (P ⊗ₖ (1 : Matrix J J ℝ)) * mixedStep u b := by
  simp only [mixedStep,matched_eq,Matrix.add_mul,Matrix.mul_add,← Matrix.mul_kronecker_mul,
    p.transpose,Matrix.mul_one,Matrix.one_mul]

omit [DecidableEq J] [DecidableEq Y] in
theorem right (q : Frame b v N) (a : Basis I) :
    mixedStep a v * ((1 : Matrix I I ℝ) ⊗ₖ Nᵀ) =
      ((1 : Matrix I I ℝ) ⊗ₖ Nᵀ) * mixedStep a b := by
  simp only [mixedStep,matched_eq,Matrix.add_mul,Matrix.mul_add,← Matrix.mul_kronecker_mul,
    q.step,Matrix.mul_one,Matrix.one_mul]

theorem mixed (p : Frame a u P) (q : Frame b v N)
    (ha : a.Stable) (hv : v.Stable)
    {L : Joint I J} {T : Joint X Y}
    (hl : Resolves (mixedStep a b) L) (ht : Resolves (mixedStep u v) T) :
    ((1 : Matrix I I ℝ) ⊗ₖ Nᵀ) * L * (P ⊗ₖ (1 : Matrix J J ℝ)) =
      (P ⊗ₖ (1 : Matrix Y Y ℝ)) * T * ((1 : Matrix X X ℝ) ⊗ₖ Nᵀ) := by
  have hx := mixed_resolves ha hv
  rw [← commute hx hl (right q a), ← commute hx ht (left p v),
    Matrix.mul_assoc,Matrix.mul_assoc]
  simp only [← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]

end
end Theory.KitaevCut.Inset.Ends.Project
