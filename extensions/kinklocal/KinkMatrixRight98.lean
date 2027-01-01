import KinkMatrixTables

/-!
# Strict positivity for the right block between 98 and 130 thousandths
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000000
set_option Elab.async false
namespace Theory.KitaevCut.KinkMatrix
noncomputable section

theorem right98Start : nn right98.mult = true := by
  decide +kernel

theorem right98End : nn right130.mult = true := by
  decide +kernel

theorem right98Check0 : strict (triple 8 rightTarget right98 right98 right98) right98S0 = true := by
  decide +kernel

theorem right98Check1 : strict (mixed 8 rightTarget right98 right130) right98S1 = true := by
  decide +kernel

theorem right98Check2 : strict (mixed 8 rightTarget right130 right98) right98S2 = true := by
  decide +kernel

theorem right98Check3 : strict (triple 8 rightTarget right130 right130 right130) right98S3 = true := by
  decide +kernel

theorem right98Valid : Valid 8 rightTarget right98 right130 :=
  approve right98Start right98End right98Check0 right98Check1 right98Check2 right98Check3

end
end Theory.KitaevCut.KinkMatrix
