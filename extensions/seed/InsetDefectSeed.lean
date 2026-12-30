import InsetDefectMetric
import InsetDefectTest

/-!
# Seed and residual tests with finite coordinate conditions
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Inset.Machine.Defect
open Matrix
noncomputable section

variable {I E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Signs (M : Model E) (b : Module.Basis I ℝ E) (J : E →ₗ[ℝ] E) : Prop where
  head : J M.a = M.a
  out : ∀ i, M.b (J (b i)) = M.b (b i)
  bit0 : ∀ i, M.T false (J (b i)) = J (M.T false (b i))
  bit1 : ∀ i, M.T true (J (b i)) = -J (M.T true (b i))

variable {M : Model E} {e r σ δ R : ℝ} {b : Module.Basis I ℝ E} {J : E →ₗ[ℝ] E}

theorem Signs.symmetry (h : Signs M b J) : M.Symmetry J := by
  have ho : M.b.comp J = M.b := b.ext fun i => h.out i
  have h₀ : (M.T false).comp J = J.comp (M.T false) := b.ext fun i => h.bit0 i
  have h₁ : (M.T true).comp J = -(J.comp (M.T true)) := b.ext fun i => h.bit1 i
  exact ⟨h.head,fun z => LinearMap.congr_fun ho z, fun z => LinearMap.congr_fun h₀ z,
    fun z => LinearMap.congr_fun h₁ z⟩

variable {d : ℕ}

structure Evidence (M : Model E) (d : ℕ) (e r R σ δ : ℝ) where
  basis : Module.Basis (Fin d) ℝ E
  sign : E →ₗ[ℝ] E
  normalized : M.b M.a = e/2
  parity : Signs M basis sign
  stable : StableBasis M r basis
  left : M.p - M.T false M.p = M.a
  right : ∀ i, M.q (basis i) - M.q (M.T false (basis i)) = M.b (basis i)
  axes : Module.Basis (Fin (4*d+2)) ℝ (Vec E)
  gram : Matrix (Fin (4*d+2)) (Fin (4*d+2)) ℝ
  defect : Checked axes (advance M e) (finish M e) gram r σ δ
  initial : headCost M e axes gram ≤ R^2

namespace Evidence

theorem ends (a : Evidence M d e r R σ δ) : M.Ends :=
  ⟨a.left,a.basis.ext fun i => a.right i⟩

theorem seed (a : Evidence M d e r R σ δ) : M.Seed e r :=
  ⟨a.normalized,⟨a.sign,a.parity.symmetry⟩,a.stable.contract⟩

variable [FiniteDimensional ℝ E]

theorem test (a : Evidence M d e r R σ δ) (h : 0 ≤ R)
    (margin : ((4*d+2:ℕ) : ℝ) * δ ≤ σ) : M.Test e r R :=
  checked_test a.ends a.stable.contract h a.defect (by simpa using margin) a.initial

theorem bound (a : Evidence M d e r R σ δ) (h : 0 ≤ R)
    (margin : ((4*d+2:ℕ) : ℝ) * δ ≤ σ) (hr : 1 < r) :
    AtMost r R (G e M.W) :=
  (a.test h margin).bound hr

end Evidence
end
end Theory.KitaevCut.Inset.Machine.Defect
