import InsetOddVerify
import InsetOddTotal
import InsetDirectBank
import InsetVaultLift
import InsetVaultRules

/-!
# A lower bound with the output vacuum removed
-/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
namespace Theory.KitaevCut.Inset.Machine.Odd
open Ends Ends.Project Matrix Galerkin Transfer Bank
noncomputable section

def Gap (r : ℝ) (L : Series → Series) : Prop :=
  ∀ {j : ℕ} {v : Series}, Short j v → v [] = 0 →
    pair r v v / 16 ≤ pair r (L v) (L v) - (L v []) ^ 2

end
end Theory.KitaevCut.Inset.Machine.Odd
