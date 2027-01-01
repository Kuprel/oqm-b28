import SiteBitsLoad
import CutSeqSmall

/-!
# The local derivative and directed determinant through 12 free bits
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000000
set_option Elab.async false

namespace Theory.KitaevCut.SiteBits
open CutBits
noncomputable section

run_cmd Lean.Elab.Command.liftCoreM do
  let source : System.FilePath := (← read).fileName
  loadSites (source.parent.getD "." / "site2.bin") 2 `Theory.KitaevCut.SiteBits.data2

theorem row2_1 : check 2 1 45742400955009932534161870629 2
    packed2.X packed2.Z data2.v1 = true := by
  decide +kernel

theorem sites2 : AllSites 2 := by
  intro i h₁ h₂
  interval_cases i
  · exact local_of_check (by decide) test2 row2_1

run_cmd Lean.Elab.Command.liftCoreM do
  let source : System.FilePath := (← read).fileName
  loadSites (source.parent.getD "." / "site3.bin") 3 `Theory.KitaevCut.SiteBits.data3

theorem row3_1 : check 3 1 39798904541814995999086587959 1
    packed3.X packed3.Z data3.v1 = true := by
  decide +kernel

theorem row3_2 : check 3 2 39798904541814995999086587959 1
    packed3.X packed3.Z data3.v2 = true := by
  decide +kernel

theorem sites3 : AllSites 3 := by
  intro i h₁ h₂
  interval_cases i
  · exact local_of_check (by decide) test3 row3_1
  · exact local_of_check (by decide) test3 row3_2

run_cmd Lean.Elab.Command.liftCoreM do
  let source : System.FilePath := (← read).fileName
  loadSites (source.parent.getD "." / "site4.bin") 4 `Theory.KitaevCut.SiteBits.data4

theorem row4_1 : check 4 1 35861114328971672954020993248 12
    packed4.X packed4.Z data4.v1 = true := by
  decide +kernel

theorem row4_2 : check 4 2 35861114328971672954020993248 12
    packed4.X packed4.Z data4.v2 = true := by
  decide +kernel

theorem row4_3 : check 4 3 35861114328971672954020993248 12
    packed4.X packed4.Z data4.v3 = true := by
  decide +kernel

theorem sites4 : AllSites 4 := by
  intro i h₁ h₂
  interval_cases i
  · exact local_of_check (by decide) test4 row4_1
  · exact local_of_check (by decide) test4 row4_2
  · exact local_of_check (by decide) test4 row4_3

run_cmd Lean.Elab.Command.liftCoreM do
  let source : System.FilePath := (← read).fileName
  loadSites (source.parent.getD "." / "site5.bin") 5 `Theory.KitaevCut.SiteBits.data5

theorem row5_1 : check 5 1 33034629408865551117566911546 3
    packed5.X packed5.Z data5.v1 = true := by
  decide +kernel

theorem row5_2 : check 5 2 33034629408865551117566911546 3
    packed5.X packed5.Z data5.v2 = true := by
  decide +kernel

theorem row5_3 : check 5 3 33034629408865551117566911546 3
    packed5.X packed5.Z data5.v3 = true := by
  decide +kernel

theorem row5_4 : check 5 4 33034629408865551117566911546 3
    packed5.X packed5.Z data5.v4 = true := by
  decide +kernel

theorem sites5 : AllSites 5 := by
  intro i h₁ h₂
  interval_cases i
  · exact local_of_check (by decide) test5 row5_1
  · exact local_of_check (by decide) test5 row5_2
  · exact local_of_check (by decide) test5 row5_3
  · exact local_of_check (by decide) test5 row5_4

run_cmd Lean.Elab.Command.liftCoreM do
  let source : System.FilePath := (← read).fileName
  loadSites (source.parent.getD "." / "site6.bin") 6 `Theory.KitaevCut.SiteBits.data6

theorem row6_1 : check 6 1 30893959787236562630163397835 13
    packed6.X packed6.Z data6.v1 = true := by
  decide +kernel

theorem row6_2 : check 6 2 30893959787236562630163397835 13
    packed6.X packed6.Z data6.v2 = true := by
  decide +kernel

theorem row6_3 : check 6 3 30893959787236562630163397835 13
    packed6.X packed6.Z data6.v3 = true := by
  decide +kernel

theorem row6_4 : check 6 4 30893959787236562630163397835 13
    packed6.X packed6.Z data6.v4 = true := by
  decide +kernel

theorem row6_5 : check 6 5 30893959787236562630163397835 13
    packed6.X packed6.Z data6.v5 = true := by
  decide +kernel

theorem sites6 : AllSites 6 := by
  intro i h₁ h₂
  interval_cases i
  · exact local_of_check (by decide) test6 row6_1
  · exact local_of_check (by decide) test6 row6_2
  · exact local_of_check (by decide) test6 row6_3
  · exact local_of_check (by decide) test6 row6_4
  · exact local_of_check (by decide) test6 row6_5

run_cmd Lean.Elab.Command.liftCoreM do
  let source : System.FilePath := (← read).fileName
  loadSites (source.parent.getD "." / "site7.bin") 7 `Theory.KitaevCut.SiteBits.data7

theorem row7_1 : check 7 1 29209095762671339914623137262 11
    packed7.X packed7.Z data7.v1 = true := by
  decide +kernel

theorem row7_2 : check 7 2 29209095762671339914623137262 11
    packed7.X packed7.Z data7.v2 = true := by
  decide +kernel

theorem row7_3 : check 7 3 29209095762671339914623137262 11
    packed7.X packed7.Z data7.v3 = true := by
  decide +kernel

theorem row7_4 : check 7 4 29209095762671339914623137262 11
    packed7.X packed7.Z data7.v4 = true := by
  decide +kernel

theorem row7_5 : check 7 5 29209095762671339914623137262 11
    packed7.X packed7.Z data7.v5 = true := by
  decide +kernel

theorem row7_6 : check 7 6 29209095762671339914623137262 11
    packed7.X packed7.Z data7.v6 = true := by
  decide +kernel

theorem sites7 : AllSites 7 := by
  intro i h₁ h₂
  interval_cases i
  · exact local_of_check (by decide) test7 row7_1
  · exact local_of_check (by decide) test7 row7_2
  · exact local_of_check (by decide) test7 row7_3
  · exact local_of_check (by decide) test7 row7_4
  · exact local_of_check (by decide) test7 row7_5
  · exact local_of_check (by decide) test7 row7_6

run_cmd Lean.Elab.Command.liftCoreM do
  let source : System.FilePath := (← read).fileName
  loadSites (source.parent.getD "." / "site8.bin") 8 `Theory.KitaevCut.SiteBits.data8

theorem row8_1 : check 8 1 27843964322101469448642754967 123
    packed8.X packed8.Z data8.v1 = true := by
  decide +kernel

theorem row8_2 : check 8 2 27843964322101469448642754967 123
    packed8.X packed8.Z data8.v2 = true := by
  decide +kernel

theorem row8_3 : check 8 3 27843964322101469448642754967 123
    packed8.X packed8.Z data8.v3 = true := by
  decide +kernel

theorem row8_4 : check 8 4 27843964322101469448642754967 123
    packed8.X packed8.Z data8.v4 = true := by
  decide +kernel

theorem row8_5 : check 8 5 27843964322101469448642754967 123
    packed8.X packed8.Z data8.v5 = true := by
  decide +kernel

theorem row8_6 : check 8 6 27843964322101469448642754967 123
    packed8.X packed8.Z data8.v6 = true := by
  decide +kernel

theorem row8_7 : check 8 7 27843964322101469448642754967 123
    packed8.X packed8.Z data8.v7 = true := by
  decide +kernel

theorem sites8 : AllSites 8 := by
  intro i h₁ h₂
  interval_cases i
  · exact local_of_check (by decide) test8 row8_1
  · exact local_of_check (by decide) test8 row8_2
  · exact local_of_check (by decide) test8 row8_3
  · exact local_of_check (by decide) test8 row8_4
  · exact local_of_check (by decide) test8 row8_5
  · exact local_of_check (by decide) test8 row8_6
  · exact local_of_check (by decide) test8 row8_7

run_cmd Lean.Elab.Command.liftCoreM do
  let source : System.FilePath := (← read).fileName
  loadSites (source.parent.getD "." / "site9.bin") 9 `Theory.KitaevCut.SiteBits.data9

theorem row9_1 : check 9 1 26712542394024845354764411281 20
    packed9.X packed9.Z data9.v1 = true := by
  decide +kernel

theorem row9_2 : check 9 2 26712542394024845354764411281 20
    packed9.X packed9.Z data9.v2 = true := by
  decide +kernel

theorem row9_3 : check 9 3 26712542394024845354764411281 20
    packed9.X packed9.Z data9.v3 = true := by
  decide +kernel

theorem row9_4 : check 9 4 26712542394024845354764411281 20
    packed9.X packed9.Z data9.v4 = true := by
  decide +kernel

theorem row9_5 : check 9 5 26712542394024845354764411281 20
    packed9.X packed9.Z data9.v5 = true := by
  decide +kernel

theorem row9_6 : check 9 6 26712542394024845354764411281 20
    packed9.X packed9.Z data9.v6 = true := by
  decide +kernel

theorem row9_7 : check 9 7 26712542394024845354764411281 20
    packed9.X packed9.Z data9.v7 = true := by
  decide +kernel

theorem row9_8 : check 9 8 26712542394024845354764411281 20
    packed9.X packed9.Z data9.v8 = true := by
  decide +kernel

theorem sites9 : AllSites 9 := by
  intro i h₁ h₂
  interval_cases i
  · exact local_of_check (by decide) test9 row9_1
  · exact local_of_check (by decide) test9 row9_2
  · exact local_of_check (by decide) test9 row9_3
  · exact local_of_check (by decide) test9 row9_4
  · exact local_of_check (by decide) test9 row9_5
  · exact local_of_check (by decide) test9 row9_6
  · exact local_of_check (by decide) test9 row9_7
  · exact local_of_check (by decide) test9 row9_8

run_cmd Lean.Elab.Command.liftCoreM do
  let source : System.FilePath := (← read).fileName
  loadSites (source.parent.getD "." / "site10.bin") 10 `Theory.KitaevCut.SiteBits.data10

theorem row10_1 : check 10 1 25757591902413475254798685472 215
    packed10.X packed10.Z data10.v1 = true := by
  decide +kernel

theorem row10_2 : check 10 2 25757591902413475254798685472 215
    packed10.X packed10.Z data10.v2 = true := by
  decide +kernel

theorem row10_3 : check 10 3 25757591902413475254798685472 215
    packed10.X packed10.Z data10.v3 = true := by
  decide +kernel

theorem row10_4 : check 10 4 25757591902413475254798685472 215
    packed10.X packed10.Z data10.v4 = true := by
  decide +kernel

theorem row10_5 : check 10 5 25757591902413475254798685472 215
    packed10.X packed10.Z data10.v5 = true := by
  decide +kernel

theorem row10_6 : check 10 6 25757591902413475254798685472 215
    packed10.X packed10.Z data10.v6 = true := by
  decide +kernel

theorem row10_7 : check 10 7 25757591902413475254798685472 215
    packed10.X packed10.Z data10.v7 = true := by
  decide +kernel

theorem row10_8 : check 10 8 25757591902413475254798685472 215
    packed10.X packed10.Z data10.v8 = true := by
  decide +kernel

theorem row10_9 : check 10 9 25757591902413475254798685472 215
    packed10.X packed10.Z data10.v9 = true := by
  decide +kernel

theorem sites10 : AllSites 10 := by
  intro i h₁ h₂
  interval_cases i
  · exact local_of_check (by decide) test10 row10_1
  · exact local_of_check (by decide) test10 row10_2
  · exact local_of_check (by decide) test10 row10_3
  · exact local_of_check (by decide) test10 row10_4
  · exact local_of_check (by decide) test10 row10_5
  · exact local_of_check (by decide) test10 row10_6
  · exact local_of_check (by decide) test10 row10_7
  · exact local_of_check (by decide) test10 row10_8
  · exact local_of_check (by decide) test10 row10_9

run_cmd Lean.Elab.Command.liftCoreM do
  let source : System.FilePath := (← read).fileName
  loadSites (source.parent.getD "." / "site11.bin") 11 `Theory.KitaevCut.SiteBits.data11

theorem row11_1 : check 11 1 24939445109966165210720913133 729
    packed11.X packed11.Z data11.v1 = true := by
  decide +kernel

theorem row11_2 : check 11 2 24939445109966165210720913133 729
    packed11.X packed11.Z data11.v2 = true := by
  decide +kernel

theorem row11_3 : check 11 3 24939445109966165210720913133 729
    packed11.X packed11.Z data11.v3 = true := by
  decide +kernel

theorem row11_4 : check 11 4 24939445109966165210720913133 729
    packed11.X packed11.Z data11.v4 = true := by
  decide +kernel

theorem row11_5 : check 11 5 24939445109966165210720913133 729
    packed11.X packed11.Z data11.v5 = true := by
  decide +kernel

theorem row11_6 : check 11 6 24939445109966165210720913133 729
    packed11.X packed11.Z data11.v6 = true := by
  decide +kernel

theorem row11_7 : check 11 7 24939445109966165210720913133 729
    packed11.X packed11.Z data11.v7 = true := by
  decide +kernel

theorem row11_8 : check 11 8 24939445109966165210720913133 729
    packed11.X packed11.Z data11.v8 = true := by
  decide +kernel

theorem row11_9 : check 11 9 24939445109966165210720913133 729
    packed11.X packed11.Z data11.v9 = true := by
  decide +kernel

theorem row11_10 : check 11 10 24939445109966165210720913133 729
    packed11.X packed11.Z data11.v10 = true := by
  decide +kernel

theorem sites11 : AllSites 11 := by
  intro i h₁ h₂
  interval_cases i
  · exact local_of_check (by decide) test11 row11_1
  · exact local_of_check (by decide) test11 row11_2
  · exact local_of_check (by decide) test11 row11_3
  · exact local_of_check (by decide) test11 row11_4
  · exact local_of_check (by decide) test11 row11_5
  · exact local_of_check (by decide) test11 row11_6
  · exact local_of_check (by decide) test11 row11_7
  · exact local_of_check (by decide) test11 row11_8
  · exact local_of_check (by decide) test11 row11_9
  · exact local_of_check (by decide) test11 row11_10

run_cmd Lean.Elab.Command.liftCoreM do
  let source : System.FilePath := (← read).fileName
  loadSites (source.parent.getD "." / "site12.bin") 12 `Theory.KitaevCut.SiteBits.data12

theorem row12_1 : check 12 1 24229682975264623484806279676 734
    packed12.X packed12.Z data12.v1 = true := by
  decide +kernel

theorem row12_2 : check 12 2 24229682975264623484806279676 734
    packed12.X packed12.Z data12.v2 = true := by
  decide +kernel

theorem row12_3 : check 12 3 24229682975264623484806279676 734
    packed12.X packed12.Z data12.v3 = true := by
  decide +kernel

theorem row12_4 : check 12 4 24229682975264623484806279676 734
    packed12.X packed12.Z data12.v4 = true := by
  decide +kernel

theorem row12_5 : check 12 5 24229682975264623484806279676 734
    packed12.X packed12.Z data12.v5 = true := by
  decide +kernel

theorem row12_6 : check 12 6 24229682975264623484806279676 734
    packed12.X packed12.Z data12.v6 = true := by
  decide +kernel

theorem row12_7 : check 12 7 24229682975264623484806279676 734
    packed12.X packed12.Z data12.v7 = true := by
  decide +kernel

theorem row12_8 : check 12 8 24229682975264623484806279676 734
    packed12.X packed12.Z data12.v8 = true := by
  decide +kernel

theorem row12_9 : check 12 9 24229682975264623484806279676 734
    packed12.X packed12.Z data12.v9 = true := by
  decide +kernel

theorem row12_10 : check 12 10 24229682975264623484806279676 734
    packed12.X packed12.Z data12.v10 = true := by
  decide +kernel

theorem row12_11 : check 12 11 24229682975264623484806279676 734
    packed12.X packed12.Z data12.v11 = true := by
  decide +kernel

theorem sites12 : AllSites 12 := by
  intro i h₁ h₂
  interval_cases i
  · exact local_of_check (by decide) test12 row12_1
  · exact local_of_check (by decide) test12 row12_2
  · exact local_of_check (by decide) test12 row12_3
  · exact local_of_check (by decide) test12 row12_4
  · exact local_of_check (by decide) test12 row12_5
  · exact local_of_check (by decide) test12 row12_6
  · exact local_of_check (by decide) test12 row12_7
  · exact local_of_check (by decide) test12 row12_8
  · exact local_of_check (by decide) test12 row12_9
  · exact local_of_check (by decide) test12 row12_10
  · exact local_of_check (by decide) test12 row12_11

theorem through12 {n : ℕ} (hn : n ≤ 12) : AllSites n := by
  interval_cases n
  · intro i hi hx; omega
  · intro i hi hx; omega
  · exact sites2
  · exact sites3
  · exact sites4
  · exact sites5
  · exact sites6
  · exact sites7
  · exact sites8
  · exact sites9
  · exact sites10
  · exact sites11
  · exact sites12

end
end Theory.KitaevCut.SiteBits
