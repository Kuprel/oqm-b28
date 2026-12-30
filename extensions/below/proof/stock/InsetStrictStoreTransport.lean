import InsetStrictStoreCompare
import InsetStrictStoreAllAux
import InsetStrictZeroWindow

/-!
# Two derivative tests suffice after the residual check
-/

set_option autoImplicit false
set_option exponentiation.threshold 1024
namespace Theory.KitaevCut.Inset.Machine.StrictStorage
open Guard Guard.Strict Machine.Dyadic Ends.Automata KitaevLimit Set
noncomputable section

theorem prepared : Ready source 635 := ⟨allAux⟩

theorem source_accurate : Accurate source 635 machine (12766/100000) (axes accepted.basis) :=
  prepared.accurate accepted StrictRun.checked (by decide)

def Tested := machine.Test (12766/100000) 1.0125 5.938e-9

theorem from_rows {c : Table} {X : Rows} (h : RowsValid source 635 c X)
    (en : energyTest source 635 X = true) : Tested :=
  verified h en source_accurate ends seeded.contract

theorem Tested.norm (h : Tested) :
    AtMost 1.0125 5.938e-9 (G (12766/100000) strictStart) := by
  rw [← Guard.Strict.series]
  exact Model.Test.bound h (by norm_num)

theorem Tested.wider (h : Tested) :
    machine.Test (12766/100000) 1.0125 5.94e-9 := by
  obtain ⟨e,c,_,X,hx,hi⟩ := h
  exact ⟨e,c,by norm_num,X,hx,hi.trans (by norm_num)⟩

end
end Theory.KitaevCut.Inset.Machine.StrictStorage
