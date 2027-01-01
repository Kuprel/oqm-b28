import SiteBitsSmall
import CutSeqLarge

/-!
# The local derivative and directed determinant through 16 free bits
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
  loadSites (source.parent.getD "." / "site13.bin") 13 `Theory.KitaevCut.SiteBits.data13

theorem row13_1 : check 13 1 23607375282587085207301645756 1559
    packed13.X packed13.Z data13.v1 = true := by
  decide +kernel

theorem row13_2 : check 13 2 23607375282587085207301645756 1559
    packed13.X packed13.Z data13.v2 = true := by
  decide +kernel

theorem row13_3 : check 13 3 23607375282587085207301645756 1559
    packed13.X packed13.Z data13.v3 = true := by
  decide +kernel

theorem row13_4 : check 13 4 23607375282587085207301645756 1559
    packed13.X packed13.Z data13.v4 = true := by
  decide +kernel

theorem row13_5 : check 13 5 23607375282587085207301645756 1559
    packed13.X packed13.Z data13.v5 = true := by
  decide +kernel

theorem row13_6 : check 13 6 23607375282587085207301645756 1559
    packed13.X packed13.Z data13.v6 = true := by
  decide +kernel

theorem row13_7 : check 13 7 23607375282587085207301645756 1559
    packed13.X packed13.Z data13.v7 = true := by
  decide +kernel

theorem row13_8 : check 13 8 23607375282587085207301645756 1559
    packed13.X packed13.Z data13.v8 = true := by
  decide +kernel

theorem row13_9 : check 13 9 23607375282587085207301645756 1559
    packed13.X packed13.Z data13.v9 = true := by
  decide +kernel

theorem row13_10 : check 13 10 23607375282587085207301645756 1559
    packed13.X packed13.Z data13.v10 = true := by
  decide +kernel

theorem row13_11 : check 13 11 23607375282587085207301645756 1559
    packed13.X packed13.Z data13.v11 = true := by
  decide +kernel

theorem row13_12 : check 13 12 23607375282587085207301645756 1559
    packed13.X packed13.Z data13.v12 = true := by
  decide +kernel

theorem sites13 : AllSites 13 := by
  intro i h₁ h₂
  interval_cases i
  · exact local_of_check (by decide) test13 row13_1
  · exact local_of_check (by decide) test13 row13_2
  · exact local_of_check (by decide) test13 row13_3
  · exact local_of_check (by decide) test13 row13_4
  · exact local_of_check (by decide) test13 row13_5
  · exact local_of_check (by decide) test13 row13_6
  · exact local_of_check (by decide) test13 row13_7
  · exact local_of_check (by decide) test13 row13_8
  · exact local_of_check (by decide) test13 row13_9
  · exact local_of_check (by decide) test13 row13_10
  · exact local_of_check (by decide) test13 row13_11
  · exact local_of_check (by decide) test13 row13_12

run_cmd Lean.Elab.Command.liftCoreM do
  let source : System.FilePath := (← read).fileName
  loadSites (source.parent.getD "." / "site14.bin") 14 `Theory.KitaevCut.SiteBits.data14

theorem row14_1 : check 14 1 23056743245115297045288682837 870
    packed14.X packed14.Z data14.v1 = true := by
  decide +kernel

theorem row14_2 : check 14 2 23056743245115297045288682837 870
    packed14.X packed14.Z data14.v2 = true := by
  decide +kernel

theorem row14_3 : check 14 3 23056743245115297045288682837 870
    packed14.X packed14.Z data14.v3 = true := by
  decide +kernel

theorem row14_4 : check 14 4 23056743245115297045288682837 870
    packed14.X packed14.Z data14.v4 = true := by
  decide +kernel

theorem row14_5 : check 14 5 23056743245115297045288682837 870
    packed14.X packed14.Z data14.v5 = true := by
  decide +kernel

theorem row14_6 : check 14 6 23056743245115297045288682837 870
    packed14.X packed14.Z data14.v6 = true := by
  decide +kernel

theorem row14_7 : check 14 7 23056743245115297045288682837 870
    packed14.X packed14.Z data14.v7 = true := by
  decide +kernel

theorem row14_8 : check 14 8 23056743245115297045288682837 870
    packed14.X packed14.Z data14.v8 = true := by
  decide +kernel

theorem row14_9 : check 14 9 23056743245115297045288682837 870
    packed14.X packed14.Z data14.v9 = true := by
  decide +kernel

theorem row14_10 : check 14 10 23056743245115297045288682837 870
    packed14.X packed14.Z data14.v10 = true := by
  decide +kernel

theorem row14_11 : check 14 11 23056743245115297045288682837 870
    packed14.X packed14.Z data14.v11 = true := by
  decide +kernel

theorem row14_12 : check 14 12 23056743245115297045288682837 870
    packed14.X packed14.Z data14.v12 = true := by
  decide +kernel

theorem row14_13 : check 14 13 23056743245115297045288682837 870
    packed14.X packed14.Z data14.v13 = true := by
  decide +kernel

theorem sites14 : AllSites 14 := by
  intro i h₁ h₂
  interval_cases i
  · exact local_of_check (by decide) test14 row14_1
  · exact local_of_check (by decide) test14 row14_2
  · exact local_of_check (by decide) test14 row14_3
  · exact local_of_check (by decide) test14 row14_4
  · exact local_of_check (by decide) test14 row14_5
  · exact local_of_check (by decide) test14 row14_6
  · exact local_of_check (by decide) test14 row14_7
  · exact local_of_check (by decide) test14 row14_8
  · exact local_of_check (by decide) test14 row14_9
  · exact local_of_check (by decide) test14 row14_10
  · exact local_of_check (by decide) test14 row14_11
  · exact local_of_check (by decide) test14 row14_12
  · exact local_of_check (by decide) test14 row14_13

run_cmd Lean.Elab.Command.liftCoreM do
  let source : System.FilePath := (← read).fileName
  loadSites (source.parent.getD "." / "site15.bin") 15 `Theory.KitaevCut.SiteBits.data15

theorem row15_1 : check 15 1 22565651409378898135378065301 1490
    packed15.X packed15.Z data15.v1 = true := by
  decide +kernel

theorem row15_2 : check 15 2 22565651409378898135378065301 1490
    packed15.X packed15.Z data15.v2 = true := by
  decide +kernel

theorem row15_3 : check 15 3 22565651409378898135378065301 1490
    packed15.X packed15.Z data15.v3 = true := by
  decide +kernel

theorem row15_4 : check 15 4 22565651409378898135378065301 1490
    packed15.X packed15.Z data15.v4 = true := by
  decide +kernel

theorem row15_5 : check 15 5 22565651409378898135378065301 1490
    packed15.X packed15.Z data15.v5 = true := by
  decide +kernel

theorem row15_6 : check 15 6 22565651409378898135378065301 1490
    packed15.X packed15.Z data15.v6 = true := by
  decide +kernel

theorem row15_7 : check 15 7 22565651409378898135378065301 1490
    packed15.X packed15.Z data15.v7 = true := by
  decide +kernel

theorem row15_8 : check 15 8 22565651409378898135378065301 1490
    packed15.X packed15.Z data15.v8 = true := by
  decide +kernel

theorem row15_9 : check 15 9 22565651409378898135378065301 1490
    packed15.X packed15.Z data15.v9 = true := by
  decide +kernel

theorem row15_10 : check 15 10 22565651409378898135378065301 1490
    packed15.X packed15.Z data15.v10 = true := by
  decide +kernel

theorem row15_11 : check 15 11 22565651409378898135378065301 1490
    packed15.X packed15.Z data15.v11 = true := by
  decide +kernel

theorem row15_12 : check 15 12 22565651409378898135378065301 1490
    packed15.X packed15.Z data15.v12 = true := by
  decide +kernel

theorem row15_13 : check 15 13 22565651409378898135378065301 1490
    packed15.X packed15.Z data15.v13 = true := by
  decide +kernel

theorem row15_14 : check 15 14 22565651409378898135378065301 1490
    packed15.X packed15.Z data15.v14 = true := by
  decide +kernel

theorem sites15 : AllSites 15 := by
  intro i h₁ h₂
  interval_cases i
  · exact local_of_check (by decide) test15 row15_1
  · exact local_of_check (by decide) test15 row15_2
  · exact local_of_check (by decide) test15 row15_3
  · exact local_of_check (by decide) test15 row15_4
  · exact local_of_check (by decide) test15 row15_5
  · exact local_of_check (by decide) test15 row15_6
  · exact local_of_check (by decide) test15 row15_7
  · exact local_of_check (by decide) test15 row15_8
  · exact local_of_check (by decide) test15 row15_9
  · exact local_of_check (by decide) test15 row15_10
  · exact local_of_check (by decide) test15 row15_11
  · exact local_of_check (by decide) test15 row15_12
  · exact local_of_check (by decide) test15 row15_13
  · exact local_of_check (by decide) test15 row15_14

run_cmd Lean.Elab.Command.liftCoreM do
  let source : System.FilePath := (← read).fileName
  loadSites (source.parent.getD "." / "site16.bin") 16 `Theory.KitaevCut.SiteBits.data16

theorem row16_1 : check 16 1 22124603319484356082006318346 2884
    packed16.X packed16.Z data16.v1 = true := by
  decide +kernel

theorem row16_2 : check 16 2 22124603319484356082006318346 2884
    packed16.X packed16.Z data16.v2 = true := by
  decide +kernel

theorem row16_3 : check 16 3 22124603319484356082006318346 2884
    packed16.X packed16.Z data16.v3 = true := by
  decide +kernel

theorem row16_4 : check 16 4 22124603319484356082006318346 2884
    packed16.X packed16.Z data16.v4 = true := by
  decide +kernel

theorem row16_5 : check 16 5 22124603319484356082006318346 2884
    packed16.X packed16.Z data16.v5 = true := by
  decide +kernel

theorem row16_6 : check 16 6 22124603319484356082006318346 2884
    packed16.X packed16.Z data16.v6 = true := by
  decide +kernel

theorem row16_7 : check 16 7 22124603319484356082006318346 2884
    packed16.X packed16.Z data16.v7 = true := by
  decide +kernel

theorem row16_8 : check 16 8 22124603319484356082006318346 2884
    packed16.X packed16.Z data16.v8 = true := by
  decide +kernel

theorem row16_9 : check 16 9 22124603319484356082006318346 2884
    packed16.X packed16.Z data16.v9 = true := by
  decide +kernel

theorem row16_10 : check 16 10 22124603319484356082006318346 2884
    packed16.X packed16.Z data16.v10 = true := by
  decide +kernel

theorem row16_11 : check 16 11 22124603319484356082006318346 2884
    packed16.X packed16.Z data16.v11 = true := by
  decide +kernel

theorem row16_12 : check 16 12 22124603319484356082006318346 2884
    packed16.X packed16.Z data16.v12 = true := by
  decide +kernel

theorem row16_13 : check 16 13 22124603319484356082006318346 2884
    packed16.X packed16.Z data16.v13 = true := by
  decide +kernel

theorem row16_14 : check 16 14 22124603319484356082006318346 2884
    packed16.X packed16.Z data16.v14 = true := by
  decide +kernel

theorem row16_15 : check 16 15 22124603319484356082006318346 2884
    packed16.X packed16.Z data16.v15 = true := by
  decide +kernel

theorem sites16 : AllSites 16 := by
  intro i h₁ h₂
  interval_cases i
  · exact local_of_check (by decide) test16 row16_1
  · exact local_of_check (by decide) test16 row16_2
  · exact local_of_check (by decide) test16 row16_3
  · exact local_of_check (by decide) test16 row16_4
  · exact local_of_check (by decide) test16 row16_5
  · exact local_of_check (by decide) test16 row16_6
  · exact local_of_check (by decide) test16 row16_7
  · exact local_of_check (by decide) test16 row16_8
  · exact local_of_check (by decide) test16 row16_9
  · exact local_of_check (by decide) test16 row16_10
  · exact local_of_check (by decide) test16 row16_11
  · exact local_of_check (by decide) test16 row16_12
  · exact local_of_check (by decide) test16 row16_13
  · exact local_of_check (by decide) test16 row16_14
  · exact local_of_check (by decide) test16 row16_15

theorem through16 {n : ℕ} (hn : n ≤ 16) : AllSites n := by
  by_cases h : n ≤ 12
  · exact through12 h
  interval_cases n
  · exact sites13
  · exact sites14
  · exact sites15
  · exact sites16

end
end Theory.KitaevCut.SiteBits
