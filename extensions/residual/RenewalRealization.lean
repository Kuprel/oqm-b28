import RenewalFourPoints

/-!
# Direct sums and finite residual data

The row and column may be rescaled, provided the embeddings intertwine
the transitions and preserve the terminal column. These are identities
on a basis. They imply the representation identity at every word length.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Machine
open Slots
noncomputable section

variable {E F U : Type}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup U] [NormedSpace ℝ U]

namespace Model

structure Maps (M : Model E) (L : Model U) (P : E →ₗ[ℝ] U) : Prop where
  out : ∀ z, L.b (P z) = M.b z
  bit : ∀ i z, L.T i (P z) = P (M.T i z)

variable {M : Model E} {N : Model F} {L : Model U}
variable {e t r R : ℝ} {P : E →ₗ[ℝ] U}

theorem Maps.read (h : M.Maps L P) (z : E) : L.read (P z) L.b = M.read z M.b := by
  funext w
  induction w generalizing z with
  | nil => exact h.out z
  | cons i w ih =>
    change L.read (L.T i (P z)) L.b w = M.read (M.T i z) M.b w
    rw [h.bit, ih]

/-- An arbitrary change of basis is allowed in this direct sum. -/
def Joined (M : Model E) (N : Model F) (t : ℝ) (L : Model U) :=
  ∃ (P : E →ₗ[ℝ] U) (Q : F →ₗ[ℝ] U), M.Maps L P ∧ N.Maps L Q ∧
    L.a = P M.a + t • Q N.a

theorem Joined.series (h : M.Joined N t L) : L.W = M.W + t • N.W := by
  obtain ⟨P,Q,hp,hq,ha⟩ := h
  rw [W,ha,read_add,read_smul,hp.read,hq.read]
  rfl

def Contraction (M : Model E) (r : ℝ) :=
  ∃ θ, 0 ≤ θ ∧ θ < 1 ∧ Contracts M.step r θ

structure Seed (M : Model E) (e r : ℝ) : Prop where
  normalized : M.b M.a = e/2
  parity : ∃ J, M.Symmetry J
  contract : M.Contraction r

structure Test (M : Model E) (e r R : ℝ) : Prop where
  ends : M.Ends
  contract : M.Contraction r
  price : 0 ≤ R
  storage : ∃ X : MatrixForm E,
    (∀ z, M.endValue e z ^ 2 + push (M.next e) r (quad X) z ≤ quad X z) ∧
      quad X (M.initial e) ≤ R^2

theorem Seed.even (h : M.Seed e r) : grade M.W = M.W := by
  obtain ⟨J,hj⟩ := h.parity
  exact hj.even

theorem Seed.empty (h : M.Seed e r) : M.W [] = e/2 := h.normalized

variable [FiniteDimensional ℝ E]

theorem Contraction.weighted (h : M.Contraction r) : Weighted r M.W := by
  obtain ⟨θ,_,ht,hc⟩ := h
  exact (stable ht hc).main_weight

theorem Test.bound (h : M.Test e r R) (hr : 1 < r) : AtMost r R (G e M.W) := by
  obtain ⟨θ,h0,ht,hc⟩ := h.contract
  obtain ⟨X,hs,hb⟩ := h.storage
  exact residual_bound e hr h.ends h0 ht hc (quad_below X) hs h.price hb

end Model

/-- One evaluation of the residual along a fixed affine path. -/
def Sample (M : Model E) (N : Model F) (e r t R : ℝ) : Prop :=
  ∃ (U : Type) (_ : NormedAddCommGroup U) (_ : NormedSpace ℝ U)
    (_ : FiniteDimensional ℝ U) (L : Model U), M.Joined N t L ∧ L.Test (e+t) r R

theorem Sample.output {M : Model E} {N : Model F} {e r t R : ℝ}
    (h : Sample M N e r t R) (hr : 1 < r) : AtMost r R (G (e+t) (M.W + t • N.W)) := by
  obtain ⟨U,ug,us,uf,L,hj,ht⟩ := h
  rw [← hj.series]
  exact ht.bound hr

end
end Theory.KitaevCut.Renewal.Machine
