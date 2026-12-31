import InsetBudget43
import InsetVaultLift
import InsetVaultRules
import InsetVaultLow0
import InsetVaultHigh0

/-!
# Bounds on the short multiplier at the lower radius
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
namespace Theory.KitaevCut.Inset.Machine.Vault
open Shell Ends Ends.Project
noncomputable section

theorem quality0 : Quality input0.model WindowCertified.low.m WindowCertified.low.P := by
  refine ⟨?_,?_,gradeL0.sym,gradeR0.sym,corr_sym input0,
    terms_switch (D := input0) gradeL0 gradeR0,corr_off input0,
    terms_opposite (D := input0) gradeL0⟩
  · rw [show WindowCertified.low.m = (428000:ℝ)/1000000 by norm_num [WindowCertified.low]]
    exact below checkedLow0
  · rw [show WindowCertified.low.P = (1532000:ℝ)/1000000 by norm_num [WindowCertified.low]]
    exact above checkedHigh0

end
end Theory.KitaevCut.Inset.Machine.Vault
