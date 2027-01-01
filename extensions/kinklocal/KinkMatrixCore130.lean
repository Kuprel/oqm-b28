import KinkMatrixTables

/-!
# Strict positivity for the core block between 130 and 180 thousandths
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000000
set_option Elab.async false
namespace Theory.KitaevCut.KinkMatrix
noncomputable section

theorem core130Start : nn core130.mult = true := by
  decide +kernel

theorem core130End : nn core180.mult = true := by
  decide +kernel

theorem core130Check0 : strict (triple 4 coreTarget core130 core130 core130) core130S0 = true := by
  decide +kernel

theorem core130Check1 : strict (mixed 4 coreTarget core130 core180) core130S1 = true := by
  decide +kernel

theorem core130Check2 : strict (mixed 4 coreTarget core180 core130) core130S2 = true := by
  decide +kernel

theorem core130Check3 : strict (triple 4 coreTarget core180 core180 core180) core130S3 = true := by
  decide +kernel

theorem core130Valid : Valid 4 coreTarget core130 core180 :=
  approve core130Start core130End core130Check0 core130Check1 core130Check2 core130Check3

end
end Theory.KitaevCut.KinkMatrix
