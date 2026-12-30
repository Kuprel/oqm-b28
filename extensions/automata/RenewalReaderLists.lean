import RenewalReaderRuns

/-!
# Readers for all inputs and outputs of the substitution lists
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends.Automata
open Matrix Galerkin Transfer
noncomputable section

variable {I J : Type} [Fintype I] [DecidableEq I] {V : Series}

def bitX : Rep x := Rep.word [false]
def bitY : Rep y := Rep.word [true]

def leftIn (e r : ℝ) (V : Series) : (i : Fin 4) → Rep (leftList e r V i).input
  | 0 => (Rep.strip r).product bitY
  | 1 => Rep.strip r
  | 2 => Rep.unit
  | 3 => Rep.unit

def leftOut (e r : ℝ) (a : Runs V) : (i : Fin 4) → Rep (leftList e r V i).output
  | 0 => Rep.unit
  | 1 => (a.start.weighted r).product bitY
  | 2 => ((a.right e).weighted r).product bitY
  | 3 => (a.start.weighted r).product (bitY.product bitX)

def shiftedIn (m : Model I J) (e r η : ℝ) (V : Series) :
    (i : Fin 4 ⊕ I × I) → Rep (shiftedList m e r η V i).input
  | .inl i => leftIn e r V i
  | .inr k => Rep.endLeft m.data.a k.2

def shiftedOut (m : Model I J) (e r η : ℝ) (a : Runs V) :
    (i : Fin 4 ⊕ I × I) → Rep (shiftedList m e r η V i).output
  | .inl i => leftOut e r a i
  | .inr k => Rep.endLeft m.data.a k.1

def rightIn (e r : ℝ) (V : Series) : (i : Fin 7) → Rep (rightList e r V i).input
  | 0 => bitY
  | 1 => (Rep.strip r).product bitY
  | 2 => Rep.unit
  | 3 => Rep.unit
  | 4 => Rep.unit
  | 5 => bitY
  | 6 => Rep.strip r

def rightOut (e r : ℝ) (a : Runs V) : (i : Fin 7) → Rep (rightList e r V i).output
  | 0 => Rep.unit
  | 1 => Rep.unit
  | 2 => bitY
  | 3 => bitY.product (a.left.weighted r)
  | 4 => bitY.product (bitX.product (a.start.weighted r))
  | 5 => bitY.product (bitY.product (a.start.weighted r))
  | 6 => bitY.product (a.start.weighted r)

end
end Theory.KitaevCut.Renewal.Ends.Automata
