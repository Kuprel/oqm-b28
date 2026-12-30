import InsetDefectSlots

/-!
# From the finite defect calculation to the residual test

A weighted transition and the output column are determined by the
input model. The only proposed matrix in this step is X.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Inset.Machine.Defect
open Matrix
noncomputable section

variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [Fintype I] [DecidableEq I] {M : Model E} {e r R σ δ : ℝ}
variable {b : Module.Basis I ℝ (Vec E)} {X : Matrix I I ℝ}

def liftForm (F : LinearMap.BilinForm ℝ (Vec E)) : MatrixForm E :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (Vec E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (Vec E →L[ℝ] ℝ)).toLinearMap.comp F)

theorem lift_quad (F : LinearMap.BilinForm ℝ (Vec E)) (z : Slots E) :
    quad (liftForm F) z = F z.vec z.vec := rfl

theorem local_bound (h : Checked b (advance M e) (finish M e) X r σ δ)
    (room : (Fintype.card I : ℝ) * δ ≤ σ) (z : Slots E) :
    M.endValue e z ^ 2 + push (M.next e) r (quad (liftForm (Matrix.toBilin b X))) z ≤
      quad (liftForm (Matrix.toBilin b X)) z := by
  exact h.step room z.vec

def headCost (M : Model E) (e : ℝ) (b : Module.Basis I ℝ (Vec E)) (X : Matrix I I ℝ) : ℝ :=
  value X (b.equivFun (M.initial e).vec) (b.equivFun (M.initial e).vec)

theorem checked_test (he : M.Ends) (hc : M.Contraction r) (hr : 0 ≤ R)
    (h : Checked b (advance M e) (finish M e) X r σ δ)
    (room : (Fintype.card I : ℝ) * δ ≤ σ)
    (cost : headCost M e b X ≤ R^2) : M.Test e r R := by
  refine ⟨he,hc,hr,liftForm (Matrix.toBilin b X),local_bound h room,?_⟩
  rw [lift_quad,matrix_value]
  exact cost

end
end Theory.KitaevCut.Inset.Machine.Defect
