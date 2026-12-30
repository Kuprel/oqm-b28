import RenewalFormComparison

/-!
# Both parity tests from the compressed comparisons

The bounded odd operator is constructed from the same two
representations as the shifted derivative at this radius.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends.Polynomial
open Matrix Galerkin Transfer
noncomputable section

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
variable {m : Model I J} {e r : ℝ} {c : Row} {V W : Series}

structure Packet (m : Model I J) (c : Row) (e r : ℝ) (W V : Series)
    (K L : Type) [Fintype K] [Fintype L] [DecidableEq K] [DecidableEq L] where
  base : m.Valid c
  gram : m.FiniteTest c.d
  left : LRep m c e r V K
  right : RRep m e r V L
  signs : opposite m.data.a.tag (tensors m.Y m.data.base)
  transfer : Tree.Difference e r c.K W V
  even : Certified 1 (discrepancy m e 1 left right m.data ∅)

namespace Packet

def Extra (p : Packet m c e r W V K L) : Prop :=
  ∃ (d : Data I J) (S : Finset Word), d.Valid c.m c.g (-1) ∧
    Certified (-1) (discrepancy m e (-1) p.left p.right.opposed d S)

def parity (p : Packet m c e r W V K L) : ParityData m c e r V K L :=
  ⟨p.left,p.right,p.signs,reads_of_zero r p.even.vanishes⟩

theorem estimate (p : Packet m c e r W V K L) (hr : 1 < r) :
    AtRadius e r W c (m.action r) (m.right r) :=
  p.parity.even p.base hr p.gram p.transfer

theorem auxiliary {p : Packet m c e r W V K L} (ho : p.Extra) (hr : 1 < r) :
    OddTestAt e r c (m.action r) := by
  obtain ⟨d,S,hd,hc⟩ := ho
  have hh : p.parity.Odd := ⟨d,S,hd,reads_of_zero r hc.vanishes⟩
  exact ParityData.odd hh p.base hr

end Packet

def At (e r : ℝ) (c : Row) (W : Series) (extra : Bool) : Prop :=
  ∃ (I J K L : Type) (_ : Fintype I) (_ : Fintype J) (_ : Fintype K) (_ : Fintype L)
    (_ : DecidableEq I) (_ : DecidableEq J) (_ : DecidableEq K) (_ : DecidableEq L)
    (m : Model I J) (V : Series) (p : Packet m c e r W V K L), extra = true → p.Extra

theorem At.sound {extra : Bool} (h : At e r c W extra) (hr : 1 < r) :
    ∃ A U : Transfer.Symbol, AtRadius e r W c A U ∧ (extra = true → OddTestAt e r c A) := by
  obtain ⟨I,J,K,L,i,j,k,l,di,dj,dk,dl,m,V,p,ho⟩ := h
  exact ⟨m.action r,m.right r,p.estimate hr,fun he => Packet.auxiliary (ho he) hr⟩

end
end Theory.KitaevCut.Renewal.Ends.Polynomial
