import InsetDefectBound

/-!
# Evaluating bilinear forms on a basis

Transitions act on row vectors. In particular an output form X
propagates as A X Aᵀ for the transition A.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Inset.Machine.Defect
open Matrix
noncomputable section

variable {I V : Type} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module ℝ V]
variable (b : Module.Basis I ℝ V) (X : Matrix I I ℝ)

def entries (F : LinearMap.BilinForm ℝ V) : Matrix I I ℝ :=
  Matrix.of fun i j => F (b i) (b j)

def row (A : V →ₗ[ℝ] V) : Matrix I I ℝ :=
  Matrix.of fun i j => b.repr (A (b i)) j

omit [DecidableEq I] in
theorem entries_value (F : LinearMap.BilinForm ℝ V) (x y : V) :
    value (entries b F) (b.equivFun x) (b.equivFun y) = F x y := by
  calc
    _ = F (∑ i, b.equivFun x i • b i) (∑ j, b.equivFun y j • b j) := by
      simp only [value,entries, Matrix.of_apply, map_sum, LinearMap.sum_apply,
        map_smul, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by rw [b.sum_equivFun,b.sum_equivFun]

theorem matrix_value (x y : V) :
    (Matrix.toBilin b X) x y = value X (b.equivFun x) (b.equivFun y) := by
  rw [Matrix.toBilin_apply]
  rfl

theorem basis_entry (i j : I) : Matrix.toBilin b X (b i) (b j) = X i j := by
  rw [matrix_value]
  simp [value,Module.Basis.equivFun_self,ite_mul, mul_ite]

theorem transport (A : V →ₗ[ℝ] V) (i j : I) :
    Matrix.toBilin b X (A (b i)) (A (b j)) =
      (row b A * X * (row b A)ᵀ) i j := by
  simp only [Matrix.toBilin_apply, Matrix.mul_apply, Matrix.transpose_apply, row,
    Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem nonpositive (F : LinearMap.BilinForm ℝ V) {σ δ : ℝ}
    (h : ∀ i j, |F (b i) (b j) + (if i = j then σ else 0)| ≤ δ)
    (room : (Fintype.card I : ℝ) * δ ≤ σ) (x : V) : F x x ≤ 0 := by
  rw [← entries_value b]
  exact shifted h room _

end
end Theory.KitaevCut.Inset.Machine.Defect
