import InsetSeedBasis
import InsetDefectPoint

/-!
# Which finite estimates still have to be checked for a fixed series?

The starting series is fixed before the estimates are supplied. Its
parity and its empty coefficient follow from the integer data.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Inset.Machine.Dyadic
open Matrix Defect Ends.Automata Galerkin
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n : ℕ} {s : Data} {e r R σ δ : ℝ}

def model (s : Data) (e : ℝ) (b : Module.Basis (Fin n) ℝ E) (p : E) (q : Column E) :=
  rebase (s.raw n e) b.equivFun p q

structure Checks (s : Data) (e r R σ δ : ℝ) (b : Module.Basis (Fin n) ℝ E)
    (p : E) (q : Column E) where
  stable : StableBasis (model s e b p q) r b
  left : p - (model s e b p q).T false p = (model s e b p q).a
  right : ∀ i, q (b i) - q ((model s e b p q).T false (b i)) = (model s e b p q).b (b i)
  axes : Module.Basis (Fin (4*n+2)) ℝ (Vec E)
  gram : Matrix (Fin (4*n+2)) (Fin (4*n+2)) ℝ
  symmetric : gramᵀ = gram
  upper : ∀ i j, Defect.block (n := n) i ≤ Defect.block (n := n) j →
    |discrepancy axes (advance (model s e b p q) e)
      (finish (model s e b p q) e) gram r σ i j| ≤ δ
  initial : headCost (model s e b p q) e axes gram ≤ R^2

variable {b : Module.Basis (Fin n) ℝ E} {p : E} {q : Column E}

def Checks.evidence (a : Checks s e r R σ δ b p q) (hp : 0 < s.tally n) :
    Evidence (model s e b p q) n e r R σ δ := by
  let hs := same_signs (s.raw n e) b.equivFun p q (s.parity n) (s.raw_symmetry n e)
  exact {
    basis := b
    sign := express b.equivFun (s.parity n)
    normalized := (same_initial (s.raw n e) b.equivFun p q).trans (s.head_dot n e hp)
    parity := ⟨hs.start,fun i => hs.stop (b i),fun i => hs.zero (b i),fun i => hs.one (b i)⟩
    stable := a.stable
    left := a.left
    right := a.right
    axes := a.axes
    gram := a.gram
    defect := residual_triangle a.symmetric a.upper
    initial := a.initial
  }

def Residual (s : Data) (n : ℕ) (e R σ δ : ℝ) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
    (_ : FiniteDimensional ℝ E) (b : Module.Basis (Fin n) ℝ E) (p : E) (q : Column E),
    Nonempty (Checks s e 1.0125 R σ δ b p q)

theorem Residual.bound (h : Residual s n e R σ δ) (hp : 0 < s.tally n)
    (hr : 0 ≤ R) (margin : ((4*n+2:ℕ) : ℝ) * δ ≤ σ) :
    AtMost 1.0125 R (G e (s.W n e)) := by
  obtain ⟨U,g,v,k,c,x,y,⟨a⟩⟩ := h
  have hb := (a.evidence hp).bound hr margin (by norm_num)
  rw [model,same_series] at hb
  exact hb

def Verified (s : Data) (n : ℕ) (e R σ δ : ℝ) (lo hi : Row) : Prop :=
  Residual s n e R σ δ ∧ VerifiedAt e 1.01175 lo (s.W n e) false ∧
    VerifiedAt e 1.0125 hi (s.W n e) true

theorem Verified.input {lo hi : Row}
    (h : Verified s n e R σ δ lo hi) (hp : 0 < s.tally n) :
    Defect.Input n e R σ δ lo hi := by
  obtain ⟨⟨U,g,v,k,c,x,y,⟨a⟩⟩,hl,hh⟩ := h
  refine ⟨U,g,v,k,model s e c x y,⟨a.evidence hp⟩,?_⟩
  rw [model,same_series]
  exact ⟨hl,hh⟩

end
end Theory.KitaevCut.Inset.Machine.Dyadic
