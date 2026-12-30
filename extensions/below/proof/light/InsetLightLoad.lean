import InsetLightData

set_option autoImplicit false
set_option maxRecDepth 120000
set_option maxHeartbeats 0
set_option exponentiation.threshold 4096
namespace Theory.KitaevCut.Inset.Machine.Light
open Shell

open Machine.Odd
open Vault

theorem checked4 : cmp (2*26) (tally 26) (times 26 pieces.pot pieces.root) pieces.rP := by decide +kernel
theorem checked5 : cmp (2*26) (tally 26) (times 26 (cost 26 l1 pieces) pieces.left) pieces.lQ := by decide +kernel
theorem checked6 : cmp (2*26) (tally 26) (times 26 (cost 26 l1 pieces) pieces.right) pieces.vQ := by decide +kernel
theorem checked7 : cmp (2*26) 26 (times 26 pieces.pot pieces.init) pieces.iP := by decide +kernel

end Theory.KitaevCut.Inset.Machine.Light
