import InsetLightData

set_option autoImplicit false
set_option maxRecDepth 120000
set_option maxHeartbeats 0
set_option exponentiation.threshold 4096
namespace Theory.KitaevCut.Inset.Machine.Light
open Shell

open Machine.Odd
open Vault

theorem checked8 : cmp (tally 26) (tally 26) (node 26 l1 pieces) pieces.bulk := by decide +kernel

end Theory.KitaevCut.Inset.Machine.Light
