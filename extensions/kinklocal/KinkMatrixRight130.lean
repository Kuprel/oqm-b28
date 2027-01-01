import KinkMatrixTables

/-!
# Strict positivity for the right block between 130 and 180 thousandths
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000000
set_option Elab.async false
namespace Theory.KitaevCut.KinkMatrix
noncomputable section

theorem right130Start : nn right130.mult = true := by
  decide +kernel

theorem right130End : nn right180.mult = true := by
  decide +kernel

theorem right130Check0 : strict (triple 8 rightTarget right130 right130 right130) right130S0 = true := by
  decide +kernel

theorem right130Check1 : strict (mixed 8 rightTarget right130 right180) right130S1 = true := by
  decide +kernel

theorem right130Check2 : strict (mixed 8 rightTarget right180 right130) right130S2 = true := by
  decide +kernel

theorem right130Check3 : strict (triple 8 rightTarget right180 right180 right180) right130S3 = true := by
  decide +kernel

theorem right130Valid : Valid 8 rightTarget right130 right180 :=
  approve right130Start right130End right130Check0 right130Check1 right130Check2 right130Check3

end
end Theory.KitaevCut.KinkMatrix
