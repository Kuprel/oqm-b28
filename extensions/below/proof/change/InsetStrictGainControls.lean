import InsetStrictGainShort
import InsetStrictGainMix0
import InsetStrictGainMix1

/-!
# The two unnormalized inputs pass the zero-run tests
-/
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024
namespace Theory.KitaevCut.Inset.Machine.StrictGain

theorem checked0 : v0.Valid 83 := by
  refine ⟨by decide +kernel,?_⟩
  exact Guard.complete (v0.check 83) 83 (by decide +kernel)

theorem checked1 : v1.Valid 83 := by
  refine ⟨by decide +kernel,?_⟩
  exact Guard.complete (v1.check 83) 83 (by decide +kernel)

end Theory.KitaevCut.Inset.Machine.StrictGain
