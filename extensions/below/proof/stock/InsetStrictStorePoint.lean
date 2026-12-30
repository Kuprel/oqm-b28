import InsetStrictStoreEvaluate
import InsetStrictStoreTable
import InsetStrictStoreX0
import InsetStrictStoreX1
import InsetStrictStoreX2
import InsetStrictStoreX3
import InsetStrictStoreX4

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
namespace Theory.KitaevCut.Inset.Machine.StrictStorage

noncomputable def X (i : ℕ) : ℕ :=
  if i < 635 then X0 i else
  if i < 1270 then X1 (i-635) else
  if i < 1905 then X2 (i-1270) else
  if i < 1907 then X3 (i-1905) else X4 (i-1907)

noncomputable def passRow := rowTest source 635 table X

theorem initialCost : energyTest source 635 X = true := by decide +kernel

end Theory.KitaevCut.Inset.Machine.StrictStorage
