import CutFastLoad

/-!
# Exact intervals for the positive signed cut root
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000000
set_option Elab.async false

namespace Theory.KitaevCut.CutBits
noncomputable section

run_cmd Lean.Elab.Command.liftCoreM do
  let source : System.FilePath := (← read).fileName
  quickFile (source.parent.getD "." / "cut17.bin") 17
    21726054135270454412613154098 1643 1299010816389442187915842890317 `Theory.KitaevCut.CutBits.packed17

theorem verified17_0 : input 17 21726054135270454412613154098 1643 1299010816389442187915842890317 packed17.X packed17.Y packed17.Z = true := by
  decide +kernel

theorem verified17_1 : box 17 1299010816389442187915842890317 packed17.X packed17.Z = true := by
  decide +kernel

theorem verified17_2 : slopeCheck 17 1299010816389442187915842890317 0 packed17.X packed17.Y = true := by
  decide +kernel

theorem verified17_3 : slopeCheck 17 1299010816389442187915842890317 1 packed17.X packed17.Y = true := by
  decide +kernel

theorem verified17_4 : residual 17 21726054135270454412613154098 1643 1299010816389442187915842890317 packed17.X = true := by
  decide +kernel

theorem verified17_5 : first 17 21726054135270454412613154098 packed17.Z packed17.J = true := by
  decide +kernel

theorem verified17_6 : gap 17 21726054135270454412613154098 1643 packed17.J = true := by
  decide +kernel

theorem test17 : passes 17 21726054135270454412613154098 1643 1299010816389442187915842890317
    packed17.X packed17.Y packed17.Z packed17.J = true := by
  simp only [passes,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨verified17_0,verified17_1⟩,verified17_2⟩,verified17_3⟩,verified17_4⟩,verified17_5⟩,verified17_6⟩

theorem root17 : Enclosed 17 21726054135270454412613154098 1643 := enclosed test17

end
end Theory.KitaevCut.CutBits
