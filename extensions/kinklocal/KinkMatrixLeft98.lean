import KinkMatrixTables

/-!
# Strict positivity for the left block between 98 and 130 thousandths
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000000
set_option Elab.async false
namespace Theory.KitaevCut.KinkMatrix
noncomputable section

theorem left98Start : nn left98.mult = true := by
  decide +kernel

theorem left98End : nn left130.mult = true := by
  decide +kernel

theorem left98Check0 : strict (triple 8 leftTarget left98 left98 left98) left98S0 = true := by
  decide +kernel

theorem left98Check1 : strict (mixed 8 leftTarget left98 left130) left98S1 = true := by
  decide +kernel

theorem left98Check2 : strict (mixed 8 leftTarget left130 left98) left98S2 = true := by
  decide +kernel

theorem left98Check3 : strict (triple 8 leftTarget left130 left130 left130) left98S3 = true := by
  decide +kernel

theorem left98Valid : Valid 8 leftTarget left98 left130 :=
  approve left98Start left98End left98Check0 left98Check1 left98Check2 left98Check3

end
end Theory.KitaevCut.KinkMatrix
