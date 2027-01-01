import CutSeqStart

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
  proposeFile (source.parent.getD "." / "cut2.bin") 2
    45742400955009932534161870629 2 2409753358320702745761505133785455 `Theory.KitaevCut.CutBits.packed2

theorem test2 : passes 2 45742400955009932534161870629 2 2409753358320702745761505133785455
    packed2.X packed2.Y packed2.Z packed2.J = true := by
  decide +kernel

theorem root2 : Enclosed 2 45742400955009932534161870629 2 := enclosed test2

run_cmd Lean.Elab.Command.liftCoreM do
  let source : System.FilePath := (← read).fileName
  proposeFile (source.parent.getD "." / "cut3.bin") 3
    39798904541814995999086587959 1 925346226062920317362374088982523 `Theory.KitaevCut.CutBits.packed3

theorem test3 : passes 3 39798904541814995999086587959 1 925346226062920317362374088982523
    packed3.X packed3.Y packed3.Z packed3.J = true := by
  decide +kernel

theorem root3 : Enclosed 3 39798904541814995999086587959 1 := enclosed test3

run_cmd Lean.Elab.Command.liftCoreM do
  let source : System.FilePath := (← read).fileName
  proposeFile (source.parent.getD "." / "cut4.bin") 4
    35861114328971672954020993248 12 262749092556177733042970512294926 `Theory.KitaevCut.CutBits.packed4

theorem test4 : passes 4 35861114328971672954020993248 12 262749092556177733042970512294926
    packed4.X packed4.Y packed4.Z packed4.J = true := by
  decide +kernel

theorem root4 : Enclosed 4 35861114328971672954020993248 12 := enclosed test4

run_cmd Lean.Elab.Command.liftCoreM do
  let source : System.FilePath := (← read).fileName
  proposeFile (source.parent.getD "." / "cut5.bin") 5
    33034629408865551117566911546 3 242336444187470220291874310704890 `Theory.KitaevCut.CutBits.packed5

theorem test5 : passes 5 33034629408865551117566911546 3 242336444187470220291874310704890
    packed5.X packed5.Y packed5.Z packed5.J = true := by
  decide +kernel

theorem root5 : Enclosed 5 33034629408865551117566911546 3 := enclosed test5

run_cmd Lean.Elab.Command.liftCoreM do
  let source : System.FilePath := (← read).fileName
  proposeFile (source.parent.getD "." / "cut6.bin") 6
    30893959787236562630163397835 13 112574008507076420176931342096272 `Theory.KitaevCut.CutBits.packed6

theorem test6 : passes 6 30893959787236562630163397835 13 112574008507076420176931342096272
    packed6.X packed6.Y packed6.Z packed6.J = true := by
  decide +kernel

theorem root6 : Enclosed 6 30893959787236562630163397835 13 := enclosed test6

run_cmd Lean.Elab.Command.liftCoreM do
  let source : System.FilePath := (← read).fileName
  proposeFile (source.parent.getD "." / "cut7.bin") 7
    29209095762671339914623137262 11 79631269482907559320500622523196 `Theory.KitaevCut.CutBits.packed7

theorem test7 : passes 7 29209095762671339914623137262 11 79631269482907559320500622523196
    packed7.X packed7.Y packed7.Z packed7.J = true := by
  decide +kernel

theorem root7 : Enclosed 7 29209095762671339914623137262 11 := enclosed test7

run_cmd Lean.Elab.Command.liftCoreM do
  let source : System.FilePath := (← read).fileName
  proposeFile (source.parent.getD "." / "cut8.bin") 8
    27843964322101469448642754967 123 49375980533282833808933099920888 `Theory.KitaevCut.CutBits.packed8

theorem test8 : passes 8 27843964322101469448642754967 123 49375980533282833808933099920888
    packed8.X packed8.Y packed8.Z packed8.J = true := by
  decide +kernel

theorem root8 : Enclosed 8 27843964322101469448642754967 123 := enclosed test8

run_cmd Lean.Elab.Command.liftCoreM do
  let source : System.FilePath := (← read).fileName
  proposeFile (source.parent.getD "." / "cut9.bin") 9
    26712542394024845354764411281 20 23757216521330179950681365874279 `Theory.KitaevCut.CutBits.packed9

theorem test9 : passes 9 26712542394024845354764411281 20 23757216521330179950681365874279
    packed9.X packed9.Y packed9.Z packed9.J = true := by
  decide +kernel

theorem root9 : Enclosed 9 26712542394024845354764411281 20 := enclosed test9

run_cmd Lean.Elab.Command.liftCoreM do
  let source : System.FilePath := (← read).fileName
  proposeFile (source.parent.getD "." / "cut10.bin") 10
    25757591902413475254798685472 215 17168731392042190548160912067197 `Theory.KitaevCut.CutBits.packed10

theorem test10 : passes 10 25757591902413475254798685472 215 17168731392042190548160912067197
    packed10.X packed10.Y packed10.Z packed10.J = true := by
  decide +kernel

theorem root10 : Enclosed 10 25757591902413475254798685472 215 := enclosed test10

run_cmd Lean.Elab.Command.liftCoreM do
  let source : System.FilePath := (← read).fileName
  proposeFile (source.parent.getD "." / "cut11.bin") 11
    24939445109966165210720913133 729 11600614470407419738545171448184 `Theory.KitaevCut.CutBits.packed11

theorem test11 : passes 11 24939445109966165210720913133 729 11600614470407419738545171448184
    packed11.X packed11.Y packed11.Z packed11.J = true := by
  decide +kernel

theorem root11 : Enclosed 11 24939445109966165210720913133 729 := enclosed test11

run_cmd Lean.Elab.Command.liftCoreM do
  let source : System.FilePath := (← read).fileName
  proposeFile (source.parent.getD "." / "cut12.bin") 12
    24229682975264623484806279676 734 8175892451094820196742537614637 `Theory.KitaevCut.CutBits.packed12

theorem test12 : passes 12 24229682975264623484806279676 734 8175892451094820196742537614637
    packed12.X packed12.Y packed12.Z packed12.J = true := by
  decide +kernel

theorem root12 : Enclosed 12 24229682975264623484806279676 734 := enclosed test12

end
end Theory.KitaevCut.CutBits
