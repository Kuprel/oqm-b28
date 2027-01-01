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
  quickFile (source.parent.getD "." / "cut18.bin") 18
    21363928830166890832383805179 488 871207579626634538746371470604 `Theory.KitaevCut.CutBits.packed18

theorem verified18_0 : input 18 21363928830166890832383805179 488 871207579626634538746371470604 packed18.X packed18.Y packed18.Z = true := by
  decide +kernel

theorem verified18_1 : box 18 871207579626634538746371470604 packed18.X packed18.Z = true := by
  decide +kernel

theorem verified18_2 : slopeCheck 18 871207579626634538746371470604 0 packed18.X packed18.Y = true := by
  decide +kernel

theorem verified18_3 : slopeCheck 18 871207579626634538746371470604 1 packed18.X packed18.Y = true := by
  decide +kernel

theorem verified18_4 : residual 18 21363928830166890832383805179 488 871207579626634538746371470604 packed18.X = true := by
  decide +kernel

theorem verified18_5 : first 18 21363928830166890832383805179 packed18.Z packed18.J = true := by
  decide +kernel

theorem verified18_6 : gap 18 21363928830166890832383805179 488 packed18.J = true := by
  decide +kernel

theorem test18 : passes 18 21363928830166890832383805179 488 871207579626634538746371470604
    packed18.X packed18.Y packed18.Z packed18.J = true := by
  simp only [passes,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨verified18_0,verified18_1⟩,verified18_2⟩,verified18_3⟩,verified18_4⟩,verified18_5⟩,verified18_6⟩

theorem root18 : Enclosed 18 21363928830166890832383805179 488 := enclosed test18

end
end Theory.KitaevCut.CutBits
