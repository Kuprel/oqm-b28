import InsetLightData

set_option autoImplicit false
set_option maxRecDepth 120000
set_option maxHeartbeats 0
set_option exponentiation.threshold 4096
namespace Theory.KitaevCut.Inset.Machine.Light
open Shell

open Machine.Odd
open Vault

theorem checked11 : tests 26 pieces.bound pieces.fbound (f l1) 26 := by decide +kernel

end Theory.KitaevCut.Inset.Machine.Light
