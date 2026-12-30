import InsetJointData

/-!
# Kernel check of the four-variable inequalities

This covers the distinct index corners of every cell, both endpoints
of the epsilon interval and both values of the second squared radius.
The same check verifies all interfaces and the two reset conditions.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Inset.Joint.Data

set_option maxRecDepth 18000 in
set_option maxHeartbeats 40000000 in
theorem checked : grid.checked = true := by decide +kernel

end Theory.KitaevCut.Inset.Joint.Data
