import InsetBudget43
import InsetVaultLift
import InsetVaultRules
import InsetVaultLow1
import InsetVaultHigh1

/-!
# Bounds on the short multiplier at the upper radius
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
namespace Theory.KitaevCut.Inset.Machine.Vault
open Shell Ends Ends.Project
noncomputable section

theorem quality1 : Quality input1.model WindowCertified.high.m WindowCertified.high.P := by
  refine ⟨?_,?_,gradeL1.sym,gradeR1.sym,corr_sym input1,
    terms_switch (D := input1) gradeL1 gradeR1,corr_off input1,
    terms_opposite (D := input1) gradeL1⟩
  · rw [show WindowCertified.high.m = (439375:ℝ)/1000000 by norm_num [WindowCertified.high]]
    exact below checkedLow1
  · rw [show WindowCertified.high.P = (1494000:ℝ)/1000000 by norm_num [WindowCertified.high]]
    exact above checkedHigh1

end
end Theory.KitaevCut.Inset.Machine.Vault
