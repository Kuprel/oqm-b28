import RenewalStripDecay

/-!
# End tests with no analytic assumption on the derivative

One pair of represented lists suffices at either radius. The odd test
uses the same list on the left and the opposite sign for the right
list. The two matrix systems for the substitutions are shared.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Matrix Galerkin Transfer
noncomputable section

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
variable {m : Model I J} {c : Row} {e r : ℝ} {W V : Series}

theorem Model.Valid.shifted_inputs (hm : m.Valid c) (hr : 1 < r) (e : ℝ) (V : Series)
    (i : Fin 4 ⊕ I × I) : Fast (shiftedList m e r c.η V i).input := by
  cases i with
  | inl j => exact left_input_fast hr e V j
  | inr j => exact hm.leftStable.margin true j.2

abbrev LRep (m : Model I J) (c : Row) (e r : ℝ) (V : Series) (K : Type)
    [Fintype K] [DecidableEq K] :=
  Realization false (shiftedList m e r c.η V) m.data.b K

abbrev RRep (m : Model I J) (e r : ℝ) (V : Series) (L : Type)
    [Fintype L] [DecidableEq L] :=
  Realization true (rightList e r V) m.data.a L

def RRep.opposed (y : RRep m e r V L) : Realization true (reverseList e r V) m.data.a L :=
  ⟨y.aux,y.position,y.outputs,y.stable,y.inputs,y.solve,y.spec⟩

structure ParityData (m : Model I J) (c : Row) (e r : ℝ) (V : Series)
    (K L : Type) [Fintype K] [Fintype L] [DecidableEq K] [DecidableEq L] where
  left : LRep m c e r V K
  right : RRep m e r V L
  signs : opposite m.data.a.tag (tensors m.Y m.data.base)
  form : m.ReadsForm e r 1 left right m.data ∅

namespace ParityData

def Odd (p : ParityData m c e r V K L) : Prop :=
  ∃ (d : Data I J) (S : Finset Word), d.Valid c.m c.g (-1) ∧
    m.ReadsForm e r (-1) p.left p.right.opposed d S

theorem even (p : ParityData m c e r V K L) (hm : m.Valid c)
    (hr : 1 < r) (ht : m.FiniteTest c.d) (hd : Tree.Difference e r c.K W V) :
    AtRadius e r W c (m.action r) (m.right r) :=
  hm.even_read hr ht p.signs hd (displayed m (by linarith) _ _ _) p.form

theorem odd {p : ParityData m c e r V K L} (hp : p.Odd) (hm : m.Valid c) (hr : 1 < r) :
    OddTestAt e r c (m.action r) := by
  obtain ⟨d,S,hd,he⟩ := hp
  exact hm.odd_read hr p.signs hd he

end ParityData

end
end Theory.KitaevCut.Renewal.Ends
