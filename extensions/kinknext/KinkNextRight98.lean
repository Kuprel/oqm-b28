import KinkNextTables

/-! Strict positivity for the right block between 98 and 180 thousandths. -/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000000
set_option Elab.async false
namespace Theory.KitaevCut.KinkNext
open KinkMatrix PackForm
noncomputable section

theorem right98Start : nn right98.mult = true := by
  decide +kernel

theorem right98End : nn right180.mult = true := by
  decide +kernel

theorem right98Check0 : PackForm.test (fastTerm 8 rightTarget right98 right98 right98) right98S0 right98R0 = true := by
  decide +kernel

theorem right98Check1 : PackForm.test (fastMiddle 8 rightTarget right98 right180) right98S1 right98R1 = true := by
  decide +kernel

theorem right98Check2 : PackForm.test (fastMiddle 8 rightTarget right180 right98) right98S2 right98R2 = true := by
  decide +kernel

theorem right98Check3 : PackForm.test (fastTerm 8 rightTarget right180 right180 right180) right98S3 right98R3 = true := by
  decide +kernel

theorem right98Good : PackForm.Good 8 rightTarget right98 right180 :=
  PackForm.accept right98Start right98End (strict_of right98Check0) (strict_of right98Check1)
    (strict_of right98Check2) (strict_of right98Check3)

end
end Theory.KitaevCut.KinkNext
