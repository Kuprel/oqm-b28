import RenewalReaderFrame

/-!
# Tests for both parity sectors through finite representations
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends.Automata
open Matrix Galerkin Transfer
noncomputable section

open _root_.Theory.KitaevCut.Renewal.Ends.Polynomial

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
variable {m : Model I J} {e r : ℝ} {c : Row} {W V : Series} {extra : Bool}

structure Kit (m : Model I J) (c : Row) (e r : ℝ) (W V : Series)
    (K L : Type) [Fintype K] [Fintype L] [DecidableEq K] [DecidableEq L] where
  radius : 1 < r
  base : m.Valid c
  gram : m.FiniteTest c.d
  v : Runs V
  left : Left m c e r v K
  right : Right m e r v L
  signs : opposite m.data.a.tag (tensors m.Y m.data.base)
  change : SmallChange e r c.K W V
  even : Reduced 1 (discrepancy m e 1 (left.read base radius) (right.read radius) m.data ∅)

namespace Kit

def packet (p : Kit m c e r W V K L) : Packet m c e r W V K L :=
  ⟨p.base,p.gram,p.left.read p.base p.radius,p.right.read p.radius,p.signs,
    p.change.sound,p.even.sound⟩

def More (p : Kit m c e r W V K L) :=
  ∃ (d : Data I J) (S : Finset Word), d.Valid c.m c.g (-1) ∧
    Reduced (-1) (discrepancy m e (-1) (p.left.read p.base p.radius)
      (p.right.read p.radius).opposed d S)

theorem More.sound {p : Kit m c e r W V K L} (h : p.More) : p.packet.Extra := by
  obtain ⟨d,S,hd,h⟩ := h
  exact ⟨d,S,hd,h.sound⟩

end Kit

def VerifiedAt (e r : ℝ) (c : Row) (W : Series) (extra : Bool) : Prop :=
  ∃ (I J K L : Type) (_ : Fintype I) (_ : Fintype J) (_ : Fintype K) (_ : Fintype L)
    (_ : DecidableEq I) (_ : DecidableEq J) (_ : DecidableEq K) (_ : DecidableEq L)
    (m : Model I J) (V : Series) (p : Kit m c e r W V K L), extra = true → p.More

theorem VerifiedAt.sound (h : VerifiedAt e r c W extra) :
    Polynomial.At e r c W extra := by
  obtain ⟨I,J,K,L,i,j,k,l,di,dj,dk,dl,m,V,p,ho⟩ := h
  exact ⟨I,J,K,L,i,j,k,l,di,dj,dk,dl,m,V,p.packet,fun ht => (ho ht).sound⟩

end
end Theory.KitaevCut.Renewal.Ends.Automata
