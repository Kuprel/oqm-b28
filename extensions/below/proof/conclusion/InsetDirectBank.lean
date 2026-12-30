import InsetRealDerivative
import InsetStrictGainImplications

/-!
# Using a lower estimate directly on the derivative pairing
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Theory.KitaevCut.Inset.Machine.Bank
open Ends Matrix Galerkin Transfer
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {m : Ends.Model I J} {e r : ℝ} {c : Row} {V W : Series}

def Estimate (m : Ends.Model I J) (e r : ℝ) (c : Row) (V : Series) : Prop :=
  ∀ {j : ℕ} {u : Series}, Short j u → Step u →
    c.g * amp r u ^ 2 ≤ pair r ((m.action r).act u) (derivG e V u) -
      c.η * pair r ((m.action r).act u) ((m.left r).act u)

end
end Theory.KitaevCut.Inset.Machine.Bank
