import KinkMatrixTables

/-!
# Strict positivity for the left block between 130 and 180 thousandths
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000000
set_option Elab.async false
namespace Theory.KitaevCut.KinkMatrix
noncomputable section

theorem left130Start : nn left130.mult = true := by
  decide +kernel

theorem left130End : nn left180.mult = true := by
  decide +kernel

theorem left130Check0 : strict (triple 8 leftTarget left130 left130 left130) left130S0 = true := by
  decide +kernel

theorem left130Check1 : strict (mixed 8 leftTarget left130 left180) left130S1 = true := by
  decide +kernel

theorem left130Check2 : strict (mixed 8 leftTarget left180 left130) left130S2 = true := by
  decide +kernel

theorem left130Check3 : strict (triple 8 leftTarget left180 left180 left180) left130S3 = true := by
  decide +kernel

theorem left130Valid : Valid 8 leftTarget left130 left180 :=
  approve left130Start left130End left130Check0 left130Check1 left130Check2 left130Check3

end
end Theory.KitaevCut.KinkMatrix
