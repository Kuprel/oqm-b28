import CutSeqSmall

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
  proposeFile (source.parent.getD "." / "cut13.bin") 13
    23607375282587085207301645756 1559 5590180916587729393070022462130 `Theory.KitaevCut.CutBits.packed13

theorem test13 : passes 13 23607375282587085207301645756 1559 5590180916587729393070022462130
    packed13.X packed13.Y packed13.Z packed13.J = true := by
  decide +kernel

theorem root13 : Enclosed 13 23607375282587085207301645756 1559 := enclosed test13

run_cmd Lean.Elab.Command.liftCoreM do
  let source : System.FilePath := (← read).fileName
  proposeFile (source.parent.getD "." / "cut14.bin") 14
    23056743245115297045288682837 870 4083141281443639756594583720523 `Theory.KitaevCut.CutBits.packed14

theorem test14 : passes 14 23056743245115297045288682837 870 4083141281443639756594583720523
    packed14.X packed14.Y packed14.Z packed14.J = true := by
  decide +kernel

theorem root14 : Enclosed 14 23056743245115297045288682837 870 := enclosed test14

run_cmd Lean.Elab.Command.liftCoreM do
  let source : System.FilePath := (← read).fileName
  proposeFile (source.parent.getD "." / "cut15.bin") 15
    22565651409378898135378065301 1490 2742747670947083914169760911901 `Theory.KitaevCut.CutBits.packed15

theorem test15 : passes 15 22565651409378898135378065301 1490 2742747670947083914169760911901
    packed15.X packed15.Y packed15.Z packed15.J = true := by
  decide +kernel

theorem root15 : Enclosed 15 22565651409378898135378065301 1490 := enclosed test15

run_cmd Lean.Elab.Command.liftCoreM do
  let source : System.FilePath := (← read).fileName
  proposeFile (source.parent.getD "." / "cut16.bin") 16
    22124603319484356082006318346 2884 1913712780386891816460213995949 `Theory.KitaevCut.CutBits.packed16

theorem test16 : passes 16 22124603319484356082006318346 2884 1913712780386891816460213995949
    packed16.X packed16.Y packed16.Z packed16.J = true := by
  decide +kernel

theorem root16 : Enclosed 16 22124603319484356082006318346 2884 := enclosed test16

end
end Theory.KitaevCut.CutBits
