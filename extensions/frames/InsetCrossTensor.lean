import InsetCrossMixed

/-!
# The crossing matrix on the smaller bases
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Theory.KitaevCut.Inset.Ends.Project
open Matrix Galerkin Transfer Finset
open scoped Kronecker
noncomputable section

variable {I J X Y : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]
  [DecidableEq I] [DecidableEq J] [DecidableEq X] [DecidableEq Y]
variable {a : Basis I} {b : Basis J} {u : Basis X} {v : Basis Y}
variable {P : Matrix I X ℝ} {N : Matrix J Y ℝ}
variable {L : Joint I J} {T : Joint X Y}

theorem as_product (L : Joint I J) (A : Matrix I I ℝ) (F : Matrix J J ℝ) :
    finiteCross L A F =
      ((1 : Matrix I I ℝ) ⊗ₖ F) * (L-1) * (Aᵀ ⊗ₖ (1 : Matrix J J ℝ)) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [finiteCross,Matrix.mul_apply,Matrix.one_apply,Fintype.sum_prod_type,
    ite_mul,mul_ite,sum_mul]
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro e _
  ring

theorem mixed_sub (p : Frame a u P) (q : Frame b v N)
    (ha : a.Stable) (hv : v.Stable)
    (hl : Resolves (mixedStep a b) L) (ht : Resolves (mixedStep u v) T) :
    ((1 : Matrix I I ℝ) ⊗ₖ Nᵀ) * (L - 1) * (P ⊗ₖ (1 : Matrix J J ℝ)) =
      (P ⊗ₖ (1 : Matrix Y Y ℝ)) * (T - 1) * ((1 : Matrix X X ℝ) ⊗ₖ Nᵀ) := by
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.sub_mul,mixed p q ha hv hl ht]
  simp only [Matrix.mul_one,← Matrix.mul_kronecker_mul,Matrix.one_mul]

theorem cross (p : Frame a u P) (q : Frame b v N)
    (ha : a.Stable) (hv : v.Stable)
    (hl : Resolves (mixedStep a b) L) (ht : Resolves (mixedStep u v) T)
    (A : Matrix X X ℝ) (F : Matrix Y Y ℝ) :
    finiteCross L (P*A*Pᵀ) (N*F*Nᵀ) =
      (P ⊗ₖ N) * finiteCross T A F * (P ⊗ₖ N)ᵀ := by
  have z := congrArg (fun H =>
    ((1 : Matrix I I ℝ) ⊗ₖ (N*F)) * H * ((Aᵀ*Pᵀ) ⊗ₖ (1 : Matrix J J ℝ)))
    (mixed_sub p q ha hv hl ht)
  rw [← Matrix.mul_assoc _ _ (P ⊗ₖ (1 : Matrix J J ℝ)),
      ← Matrix.mul_assoc _ _ (L-1), ← Matrix.mul_assoc _ _ ((1 : Matrix X X ℝ) ⊗ₖ Nᵀ),
      ← Matrix.mul_assoc _ _ (T-1),
      Matrix.mul_assoc _ (P ⊗ₖ (1 : Matrix J J ℝ)), Matrix.mul_assoc _ ((1 : Matrix X X ℝ) ⊗ₖ Nᵀ)] at z
  rw [as_product, as_product, trans_tensor, ← Matrix.mul_assoc _ _ (Aᵀ ⊗ₖ (1 : Matrix Y Y ℝ)),
      ← Matrix.mul_assoc _ _ (T-1), Matrix.mul_assoc _ (Aᵀ ⊗ₖ (1 : Matrix Y Y ℝ))]
  simp only [transpose_mul,transpose_transpose,← Matrix.mul_kronecker_mul,
    Matrix.one_mul,Matrix.mul_one,Matrix.mul_assoc] at z ⊢
  exact z

end
end Theory.KitaevCut.Inset.Ends.Project
