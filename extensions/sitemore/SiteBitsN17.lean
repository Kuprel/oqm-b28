import SiteBitsLarge
import CutFastN17

/-!
# The local derivative and directed determinant through 17 free bits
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
  loadSites (source.parent.getD "." / "site17.bin") 17 `Theory.KitaevCut.SiteBits.data17

theorem row17_1 : check 17 1 21726054135270454412613154098 1643
    packed17.X packed17.Z data17.v1 = true := by
  decide +kernel

theorem row17_2 : check 17 2 21726054135270454412613154098 1643
    packed17.X packed17.Z data17.v2 = true := by
  decide +kernel

theorem row17_3 : check 17 3 21726054135270454412613154098 1643
    packed17.X packed17.Z data17.v3 = true := by
  decide +kernel

theorem row17_4 : check 17 4 21726054135270454412613154098 1643
    packed17.X packed17.Z data17.v4 = true := by
  decide +kernel

theorem row17_5 : check 17 5 21726054135270454412613154098 1643
    packed17.X packed17.Z data17.v5 = true := by
  decide +kernel

theorem row17_6 : check 17 6 21726054135270454412613154098 1643
    packed17.X packed17.Z data17.v6 = true := by
  decide +kernel

theorem row17_7 : check 17 7 21726054135270454412613154098 1643
    packed17.X packed17.Z data17.v7 = true := by
  decide +kernel

theorem row17_8 : check 17 8 21726054135270454412613154098 1643
    packed17.X packed17.Z data17.v8 = true := by
  decide +kernel

theorem row17_9 : check 17 9 21726054135270454412613154098 1643
    packed17.X packed17.Z data17.v9 = true := by
  decide +kernel

theorem row17_10 : check 17 10 21726054135270454412613154098 1643
    packed17.X packed17.Z data17.v10 = true := by
  decide +kernel

theorem row17_11 : check 17 11 21726054135270454412613154098 1643
    packed17.X packed17.Z data17.v11 = true := by
  decide +kernel

theorem row17_12 : check 17 12 21726054135270454412613154098 1643
    packed17.X packed17.Z data17.v12 = true := by
  decide +kernel

theorem row17_13 : check 17 13 21726054135270454412613154098 1643
    packed17.X packed17.Z data17.v13 = true := by
  decide +kernel

theorem row17_14 : check 17 14 21726054135270454412613154098 1643
    packed17.X packed17.Z data17.v14 = true := by
  decide +kernel

theorem row17_15 : check 17 15 21726054135270454412613154098 1643
    packed17.X packed17.Z data17.v15 = true := by
  decide +kernel

theorem row17_16 : check 17 16 21726054135270454412613154098 1643
    packed17.X packed17.Z data17.v16 = true := by
  decide +kernel

theorem sites17 : AllSites 17 := by
  intro i h₁ h₂
  interval_cases i
  · exact local_of_check (by decide) test17 row17_1
  · exact local_of_check (by decide) test17 row17_2
  · exact local_of_check (by decide) test17 row17_3
  · exact local_of_check (by decide) test17 row17_4
  · exact local_of_check (by decide) test17 row17_5
  · exact local_of_check (by decide) test17 row17_6
  · exact local_of_check (by decide) test17 row17_7
  · exact local_of_check (by decide) test17 row17_8
  · exact local_of_check (by decide) test17 row17_9
  · exact local_of_check (by decide) test17 row17_10
  · exact local_of_check (by decide) test17 row17_11
  · exact local_of_check (by decide) test17 row17_12
  · exact local_of_check (by decide) test17 row17_13
  · exact local_of_check (by decide) test17 row17_14
  · exact local_of_check (by decide) test17 row17_15
  · exact local_of_check (by decide) test17 row17_16

theorem through17 {n : ℕ} (hn : n ≤ 17) : AllSites n := by
  by_cases h : n ≤ 16
  · exact through16 h
  interval_cases n
  · exact sites17

end
end Theory.KitaevCut.SiteBits
