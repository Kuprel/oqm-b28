import InsetLightData

set_option autoImplicit false
set_option maxRecDepth 120000
set_option maxHeartbeats 0
set_option exponentiation.threshold 4096
namespace Theory.KitaevCut.Inset.Machine.Light
open Shell

open Machine.Odd
open Vault

theorem checked0 : cmp (2*26) (tally 26) (hub 26 l1) pieces.root := by decide +kernel
theorem checked1 : cmp (2*26) (tally 26) (limb 26 l1 false) pieces.left := by decide +kernel
theorem checked2 : cmp (2*26) (tally 26) (limb 26 l1 true) pieces.right := by decide +kernel
theorem checked3 : cmp (2*26) 26 (rows2 26 (ident l1) (Machine.Odd.y l1)) pieces.init := by decide +kernel

end Theory.KitaevCut.Inset.Machine.Light
