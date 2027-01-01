import KinkNextTables

/-! Strict positivity for the left block between 98 and 180 thousandths. -/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000000
set_option Elab.async false
namespace Theory.KitaevCut.KinkNext
open KinkMatrix PackForm
noncomputable section

theorem left98Start : nn left98.mult = true := by
  decide +kernel

theorem left98End : nn left180.mult = true := by
  decide +kernel

theorem left98Check0 : PackForm.test (fastTerm 8 leftTarget left98 left98 left98) left98S0 left98R0 = true := by
  decide +kernel

theorem left98Check1 : PackForm.test (fastMiddle 8 leftTarget left98 left180) left98S1 left98R1 = true := by
  decide +kernel

theorem left98Check2 : PackForm.test (fastMiddle 8 leftTarget left180 left98) left98S2 left98R2 = true := by
  decide +kernel

theorem left98Check3 : PackForm.test (fastTerm 8 leftTarget left180 left180 left180) left98S3 left98R3 = true := by
  decide +kernel

theorem left98Good : PackForm.Good 8 leftTarget left98 left180 :=
  PackForm.accept left98Start left98End (strict_of left98Check0) (strict_of left98Check1)
    (strict_of left98Check2) (strict_of left98Check3)

end
end Theory.KitaevCut.KinkNext
