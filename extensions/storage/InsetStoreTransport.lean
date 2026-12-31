import InsetStoreCompare
import InsetStoreAllAux
import InsetZeroWindow

/-!
# Two derivative tests suffice after the residual check
-/

set_option autoImplicit false
set_option exponentiation.threshold 1024
namespace Theory.KitaevCut.Inset.Machine.Storage
open Guard Machine.Dyadic Ends.Automata KitaevLimit Set
noncomputable section

theorem prepared : Ready source 1115 := ⟨allAux⟩

theorem source_accurate : Accurate source 1115 machine (12943/100000) (axes accepted.basis) :=
  prepared.accurate accepted ZeroRun.checked (by decide)

structure Derivatives : Prop where
  low : VerifiedAt (12943/100000) 1.01175 WindowPoint.low start₁ false
  high : VerifiedAt (12943/100000) 1.0125 WindowPoint.high start₁ true

def Tested := machine.Test (12943/100000) 1.0125 4.562e-9

theorem from_rows {c : Table} {X : Rows} (h : RowsValid source 1115 c X)
    (en : energyTest source 1115 X = true) : Tested :=
  verified h en source_accurate ends seeded.contract

theorem Tested.norm (h : Tested) :
    AtMost 1.0125 4.562e-9 (G (12943/100000) start₁) := by
  rw [← Guard.series]
  exact Model.Test.bound h (by norm_num)

theorem Tested.wider (h : Tested) :
    machine.Test (12943/100000) 1.0125 4.70e-9 := by
  obtain ⟨e,c,_,X,hx,hi⟩ := h
  exact ⟨e,c,by norm_num,X,hx,hi.trans (by norm_num)⟩

theorem Tested.second (h : Tested) (dv : Derivatives) : Ends.Automata.Second := by
  refine ⟨Space 1115,inferInstance,inferInstance,inferInstance,machine,
    seeded,h.wider,?_,?_⟩
  · rw [Guard.series]
    exact dv.low
  · rw [Guard.series]
    exact dv.high

end
end Theory.KitaevCut.Inset.Machine.Storage
