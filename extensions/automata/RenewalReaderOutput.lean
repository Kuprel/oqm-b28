import RenewalReaderLists

/-!
# Output columns from finite tables

The two lists use opposite reading directions. The stable auxiliary
bases and their mixed solves stay independent. A separate comparison
of each output against a selected row suffices.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends.Automata
open Matrix Galerkin Transfer
noncomputable section

variable {I J K L U : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
variable {m : Model I J} {c : Row} {e r : ℝ} {V : Series}
variable {f g : Series}

def Tied (a : Rep f) (b : Rep g) :=
  ∃ (X : Type) (_ : Fintype X), Nonempty (Table a b X)

theorem Tied.sound {a : Rep f} {b : Rep g} (h : Tied a b) : f = g := by
  obtain ⟨_,_,⟨t⟩⟩ := h
  exact t.sound

structure Outputs (d : Bool) (l : U → Substitution)
    (a : ∀ i, Rep (l i).output) (b : Basis J) (K : Type)
    [Fintype K] [DecidableEq K] where
  aux : Basis K
  row : U → K
  hits (i : U) : Tied (a i) (Rep.endColumn aux (!d) (row i))
  stable : aux.Stable
  solve : Joint K J
  spec : Resolves (mixedStep aux b) solve

def Outputs.realize {d : Bool} {l : U → Substitution} {b : Basis J}
    {a : ∀ i, Rep (l i).output} (h : Outputs d l a b K)
    (hi : ∀ i, Fast (l i).input) : Realization d l b K :=
  ⟨h.aux,h.row,fun i => (h.hits i).sound,h.stable,hi,h.solve,h.spec⟩

abbrev Left (m : Model I J) (c : Row) (e r : ℝ) (v : Runs V) (K : Type)
    [Fintype K] [DecidableEq K] :=
  Outputs false (shiftedList m e r c.η V) (shiftedOut m e r c.η v) m.data.b K

abbrev Right (m : Model I J) (e r : ℝ) (v : Runs V) (L : Type)
    [Fintype L] [DecidableEq L] :=
  Outputs true (rightList e r V) (rightOut e r v) m.data.a L

def Left.read {v : Runs V} (h : Left m c e r v K) (hm : m.Valid c) (hr : 1 < r) :
    LRep m c e r V K := h.realize (hm.shifted_inputs hr e V)

def Right.read {v : Runs V} (h : Right m e r v L) (hr : 1 < r) :
    RRep m e r V L := h.realize (right_input_fast hr e V)

end
end Theory.KitaevCut.Renewal.Ends.Automata
