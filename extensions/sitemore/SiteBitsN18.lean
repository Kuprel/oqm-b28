import SiteBitsN17
import CutFastN18

/-!
# The local derivative and directed determinant through 18 free bits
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
  loadSites (source.parent.getD "." / "site18.bin") 18 `Theory.KitaevCut.SiteBits.data18

theorem row18_1 : check 18 1 21363928830166890832383805179 488
    packed18.X packed18.Z data18.v1 = true := by
  decide +kernel

theorem row18_2 : check 18 2 21363928830166890832383805179 488
    packed18.X packed18.Z data18.v2 = true := by
  decide +kernel

theorem row18_3 : check 18 3 21363928830166890832383805179 488
    packed18.X packed18.Z data18.v3 = true := by
  decide +kernel

theorem row18_4 : check 18 4 21363928830166890832383805179 488
    packed18.X packed18.Z data18.v4 = true := by
  decide +kernel

theorem row18_5 : check 18 5 21363928830166890832383805179 488
    packed18.X packed18.Z data18.v5 = true := by
  decide +kernel

theorem row18_6 : check 18 6 21363928830166890832383805179 488
    packed18.X packed18.Z data18.v6 = true := by
  decide +kernel

theorem row18_7 : check 18 7 21363928830166890832383805179 488
    packed18.X packed18.Z data18.v7 = true := by
  decide +kernel

theorem row18_8 : check 18 8 21363928830166890832383805179 488
    packed18.X packed18.Z data18.v8 = true := by
  decide +kernel

theorem row18_9 : check 18 9 21363928830166890832383805179 488
    packed18.X packed18.Z data18.v9 = true := by
  decide +kernel

theorem row18_10 : check 18 10 21363928830166890832383805179 488
    packed18.X packed18.Z data18.v10 = true := by
  decide +kernel

theorem row18_11 : check 18 11 21363928830166890832383805179 488
    packed18.X packed18.Z data18.v11 = true := by
  decide +kernel

theorem row18_12 : check 18 12 21363928830166890832383805179 488
    packed18.X packed18.Z data18.v12 = true := by
  decide +kernel

theorem row18_13 : check 18 13 21363928830166890832383805179 488
    packed18.X packed18.Z data18.v13 = true := by
  decide +kernel

theorem row18_14 : check 18 14 21363928830166890832383805179 488
    packed18.X packed18.Z data18.v14 = true := by
  decide +kernel

theorem row18_15 : check 18 15 21363928830166890832383805179 488
    packed18.X packed18.Z data18.v15 = true := by
  decide +kernel

theorem row18_16 : check 18 16 21363928830166890832383805179 488
    packed18.X packed18.Z data18.v16 = true := by
  decide +kernel

theorem row18_17 : check 18 17 21363928830166890832383805179 488
    packed18.X packed18.Z data18.v17 = true := by
  decide +kernel

theorem sites18 : AllSites 18 := by
  intro i h₁ h₂
  interval_cases i
  · exact local_of_check (by decide) test18 row18_1
  · exact local_of_check (by decide) test18 row18_2
  · exact local_of_check (by decide) test18 row18_3
  · exact local_of_check (by decide) test18 row18_4
  · exact local_of_check (by decide) test18 row18_5
  · exact local_of_check (by decide) test18 row18_6
  · exact local_of_check (by decide) test18 row18_7
  · exact local_of_check (by decide) test18 row18_8
  · exact local_of_check (by decide) test18 row18_9
  · exact local_of_check (by decide) test18 row18_10
  · exact local_of_check (by decide) test18 row18_11
  · exact local_of_check (by decide) test18 row18_12
  · exact local_of_check (by decide) test18 row18_13
  · exact local_of_check (by decide) test18 row18_14
  · exact local_of_check (by decide) test18 row18_15
  · exact local_of_check (by decide) test18 row18_16
  · exact local_of_check (by decide) test18 row18_17

theorem through18 {n : ℕ} (hn : n ≤ 18) : AllSites n := by
  by_cases h : n ≤ 17
  · exact through17 h
  interval_cases n
  · exact sites18

end
end Theory.KitaevCut.SiteBits
