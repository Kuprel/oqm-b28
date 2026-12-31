import InsetGuardReader

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
namespace Theory.KitaevCut.Inset.Machine.Storage

noncomputable def leftL : Nat → Nat := guardRows% "values/L.bin" size 75820 count 1115
noncomputable def leftK : Nat → Nat := guardRows% "values/K.bin" size 75820 count 1115
noncomputable def moveR : Nat → Nat := guardRows% "values/R.bin" size 75820 count 1115
noncomputable def tailH : Nat → Nat := guardRows% "values/H.bin" size 75820 count 1115

end Theory.KitaevCut.Inset.Machine.Storage
