import InsetGuardReader
import InsetZeroData
import InsetStoreCoeffs

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
namespace Theory.KitaevCut.Inset.Machine.Storage

noncomputable def source : Source :=
  ⟨Dyadic.windowData, ZeroRun.proposed, ⟨
    (guardRows% "values/u.bin" size 69130 count 1) 0,
    (guardRows% "values/v.bin" size 69130 count 1) 0,
    (guardRows% "values/w.bin" size 69130 count 1) 0⟩⟩

noncomputable def passAux := auxTest source 1115

end Theory.KitaevCut.Inset.Machine.Storage
