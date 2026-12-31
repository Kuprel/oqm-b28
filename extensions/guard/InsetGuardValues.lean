import InsetGuardReader
import InsetGuardCore
import InsetSeedWindowData

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0
namespace Theory.KitaevCut.Inset.Machine.Guard

noncomputable def Lf : ℕ → ℕ := guardRows% "values/FactorForward.bin" size 39025 count 1115
noncomputable def Lr : ℕ → ℕ := guardRows% "values/FactorReverse.bin" size 39025 count 1115
noncomputable def Df : ℕ → ℕ := guardRows% "values/ProductForward.bin" size 39025 count 1115
noncomputable def Dr : ℕ → ℕ := guardRows% "values/ProductReverse.bin" size 39025 count 1115

noncomputable def proposal : Proposal := ⟨Lf,Lr,Df,Dr⟩

noncomputable def validRow := rowTest Dyadic.windowData 1115 proposal

end Theory.KitaevCut.Inset.Machine.Guard
