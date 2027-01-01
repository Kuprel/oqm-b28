import RiseBitsRadius
import CutNextN21

/-!
# Local signed overlap values on 21 free bits
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000000
set_option Elab.async false

namespace Theory.KitaevCut.RiseBits
open CutBits
noncomputable section

theorem radius21 : fits 14 7 grid21.Z = true := by
  decide +kernel

theorem overlap21_0 : sample 14 7 grid21.X 0 = 1123585 := by
  decide +kernel

theorem overlap21_1 : sample 14 7 grid21.X 1 = 1308429 := by
  decide +kernel

theorem overlap21_2 : sample 14 7 grid21.X 2 = 1521648 := by
  decide +kernel

theorem overlap21_3 : sample 14 7 grid21.X 3 = 1686628 := by
  decide +kernel

theorem overlap21_4 : sample 14 7 grid21.X 4 = 1821705 := by
  decide +kernel

theorem overlap21_5 : sample 14 7 grid21.X 5 = 1930904 := by
  decide +kernel

theorem overlap21_6 : sample 14 7 grid21.X 6 = 2017888 := by
  decide +kernel

theorem overlap21_7 : sample 14 7 grid21.X 7 = 2085085 := by
  decide +kernel

theorem overlap21_8 : sample 14 7 grid21.X 8 = 2134184 := by
  decide +kernel

theorem overlap21_9 : sample 14 7 grid21.X 9 = 2166329 := by
  decide +kernel

theorem overlap21_10 : sample 14 7 grid21.X 10 = 2182230 := by
  decide +kernel

end
end Theory.KitaevCut.RiseBits
