import InsetReaderPacket

/-!
# Conditions on the preconditioner only

Both radii use a fixed short series and a certified comparison with
the long series. The conditions below involve only the short series.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Inset.Ends.Automata
open Matrix Galerkin Transfer
open _root_.Theory.KitaevCut.Inset.Ends.Polynomial
noncomputable section

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
variable {m : Model I J} {e r : ℝ} {c : Row} {W V : Series} {extra : Bool}

structure Conditions (m : Model I J) (c : Row) (e r : ℝ) (V : Series)
    (K L : Type) [Fintype K] [Fintype L] [DecidableEq K] [DecidableEq L] where
  radius : 1 < r
  base : m.Valid c
  gram : m.FiniteTest c.d
  v : Runs V
  left : Left m c e r v K
  right : Right m e r v L
  signs : opposite m.data.a.tag (tensors m.Y m.data.base)
  even : Reduced 1 (discrepancy m e 1 (left.read base radius) (right.read radius) m.data ∅)

def Conditions.odd (p : Conditions m c e r V K L) :=
  ∃ (d : Data I J) (S : Finset Word), d.Valid c.m c.g (-1) ∧
    Reduced (-1) (discrepancy m e (-1) (p.left.read p.base p.radius)
      (p.right.read p.radius).opposed d S)

def Boundary (e r : ℝ) (c : Row) (V : Series) (extra : Bool) : Prop :=
  ∃ (I J K L : Type) (_ : Fintype I) (_ : Fintype J) (_ : Fintype K) (_ : Fintype L)
    (_ : DecidableEq I) (_ : DecidableEq J) (_ : DecidableEq K) (_ : DecidableEq L)
    (m : Model I J) (p : Conditions m c e r V K L), extra = true → p.odd

theorem Boundary.complete (h : Boundary e r c V extra) (a : SmallChange e r c.K W V) :
    VerifiedAt e r c W extra := by
  obtain ⟨I,J,K,L,i,j,k,l,di,dj,dk,dl,m,p,ho⟩ := h
  exact ⟨I,J,K,L,i,j,k,l,di,dj,dk,dl,m,V,
    ⟨p.radius,p.base,p.gram,p.v,p.left,p.right,p.signs,a,p.even⟩,ho⟩

end
end Theory.KitaevCut.Inset.Ends.Automata
