import KinkNextTables

/-! Strict positivity for the core block between 98 and 180 thousandths. -/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000000
set_option Elab.async false
namespace Theory.KitaevCut.KinkNext
open KinkMatrix PackForm
noncomputable section

theorem core98Start : nn core98.mult = true := by
  decide +kernel

theorem core98End : nn core180.mult = true := by
  decide +kernel

theorem core98Check0 : PackForm.test (fastTerm 4 coreTarget core98 core98 core98) core98S0 core98R0 = true := by
  decide +kernel

theorem core98Check1 : PackForm.test (fastMiddle 4 coreTarget core98 core180) core98S1 core98R1 = true := by
  decide +kernel

theorem core98Check2 : PackForm.test (fastMiddle 4 coreTarget core180 core98) core98S2 core98R2 = true := by
  decide +kernel

theorem core98Check3 : PackForm.test (fastTerm 4 coreTarget core180 core180 core180) core98S3 core98R3 = true := by
  decide +kernel

theorem core98Good : PackForm.Good 4 coreTarget core98 core180 :=
  PackForm.accept core98Start core98End (strict_of core98Check0) (strict_of core98Check1)
    (strict_of core98Check2) (strict_of core98Check3)

end
end Theory.KitaevCut.KinkNext
