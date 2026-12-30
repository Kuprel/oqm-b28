import InsetVaultGrade
import InsetShellInput0
import InsetShellInput1

/-!
# Checking the two grade decompositions at both radii
-/

set_option autoImplicit false
set_option maxRecDepth 120000
set_option maxHeartbeats 0
namespace Theory.KitaevCut.Inset.Machine.Vault
open Shell

theorem gradeL0 : grading l0 26 true := grading_of_grades (by decide +kernel)
theorem gradeR0 : grading r0 38 false := grading_of_grades (by decide +kernel)
theorem gradeL1 : grading l1 26 true := grading_of_grades (by decide +kernel)
theorem gradeR1 : grading r1 38 false := grading_of_grades (by decide +kernel)

end Theory.KitaevCut.Inset.Machine.Vault
