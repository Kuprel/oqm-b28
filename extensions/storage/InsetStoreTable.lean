import InsetStorePacking
import InsetStoreLiterals
import InsetStoreVectors

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
namespace Theory.KitaevCut.Inset.Machine.Storage

noncomputable def table : Table := ⟨leftL,leftK,moveR,tailH,
  (guardRows% "values/cy.bin" size 75820 count 1) 0,
  (guardRows% "values/cx.bin" size 75820 count 1) 0,
  (guardRows% "values/last.bin" size 303416 count 1) 0,
  (guardRows% "values/even.bin" size 303416 count 1) 0,
  (guardRows% "values/odd.bin" size 303416 count 1) 0⟩

noncomputable def passCol := colTest source 1115 table

theorem vectors_ok : vectors source 1115 table = true := by decide +kernel

end Theory.KitaevCut.Inset.Machine.Storage
