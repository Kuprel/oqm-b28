import InsetStoreEvaluate
import InsetStoreTable
import InsetStoreX0
import InsetStoreX1
import InsetStoreX2
import InsetStoreX3
import InsetStoreX4

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
namespace Theory.KitaevCut.Inset.Machine.Storage

noncomputable def X (i : ℕ) : ℕ :=
  if i < 1115 then X0 i else
  if i < 2230 then X1 (i-1115) else
  if i < 3345 then X2 (i-2230) else
  if i < 3347 then X3 (i-3345) else X4 (i-3347)

noncomputable def passRow := rowTest source 1115 table X

theorem initialCost : energyTest source 1115 X = true := by decide +kernel

end Theory.KitaevCut.Inset.Machine.Storage
