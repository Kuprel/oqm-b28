import InsetGuardSolve

/-!
# Only the displacement and initial-energy inequalities remain for the residual
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Inset.Machine.Guard
open Defect Machine.Dyadic Matrix
noncomputable section

variable {s : Data} {n : ℕ} {V : Proposal} {e R σ δ : ℝ}

structure Estimate (h : Accepted s n V) (e R σ δ : ℝ) where
  axes : Module.Basis (Fin (4*n+2)) ℝ (Vec (Space n))
  gram : Matrix (Fin (4*n+2)) (Fin (4*n+2)) ℝ
  symmetric : gramᵀ = gram
  upper : ∀ i j, Defect.block (n := n) i ≤ Defect.block (n := n) j →
    |discrepancy axes (advance (actual h e) e) (finish (actual h e) e)
      gram 1.0125 σ i j| ≤ δ
  initial : headCost (actual h e) e axes gram ≤ R^2

variable {h : Accepted s n V}

def Estimate.checked (a : Estimate h e R σ δ) :
    Checks s e 1.0125 R σ δ h.basis (left h e) (right h e) where
  stable := h.stable e _ _
  left := (h.ends e).left
  right i := LinearMap.congr_fun (h.ends e).right (h.basis i)
  axes := a.axes
  gram := a.gram
  symmetric := a.symmetric
  upper := a.upper
  initial := a.initial

theorem Estimate.test (a : Estimate h e R σ δ) : Residual s n e R σ δ :=
  ⟨Space n,inferInstance,inferInstance,inferInstance,h.basis,_,_,⟨a.checked⟩⟩

end
end Theory.KitaevCut.Inset.Machine.Guard
