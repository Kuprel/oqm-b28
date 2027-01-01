import KinkMatrixTables

/-!
# Strict positivity for the core block between 98 and 130 thousandths
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000000
set_option Elab.async false
namespace Theory.KitaevCut.KinkMatrix
noncomputable section

theorem core98Start : nn core98.mult = true := by
  decide +kernel

theorem core98End : nn core130.mult = true := by
  decide +kernel

theorem core98Check0 : strict (triple 4 coreTarget core98 core98 core98) core98S0 = true := by
  decide +kernel

theorem core98Check1 : strict (mixed 4 coreTarget core98 core130) core98S1 = true := by
  decide +kernel

theorem core98Check2 : strict (mixed 4 coreTarget core130 core98) core98S2 = true := by
  decide +kernel

theorem core98Check3 : strict (triple 4 coreTarget core130 core130 core130) core98S3 = true := by
  decide +kernel

theorem core98Valid : Valid 4 coreTarget core98 core130 :=
  approve core98Start core98End core98Check0 core98Check1 core98Check2 core98Check3

end
end Theory.KitaevCut.KinkMatrix
