import RiseBitsRadius
import CutGridN20

/-!
# Local signed overlap values on 20 free bits
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000000
set_option Elab.async false

namespace Theory.KitaevCut.RiseBits
open CutBits
noncomputable section

theorem radius20 : fits 14 6 grid20.Z = true := by
  decide +kernel

theorem overlap20_0 : sample 14 6 grid20.X 0 = 1092305 := by
  decide +kernel

theorem overlap20_1 : sample 14 6 grid20.X 1 = 1270048 := by
  decide +kernel

theorem overlap20_2 : sample 14 6 grid20.X 2 = 1474618 := by
  decide +kernel

theorem overlap20_3 : sample 14 6 grid20.X 3 = 1631626 := by
  decide +kernel

theorem overlap20_4 : sample 14 6 grid20.X 4 = 1759053 := by
  decide +kernel

theorem overlap20_5 : sample 14 6 grid20.X 5 = 1860839 := by
  decide +kernel

theorem overlap20_6 : sample 14 6 grid20.X 6 = 1940550 := by
  decide +kernel

theorem overlap20_7 : sample 14 6 grid20.X 7 = 2000519 := by
  decide +kernel

theorem overlap20_8 : sample 14 6 grid20.X 8 = 2042337 := by
  decide +kernel

theorem overlap20_9 : sample 14 6 grid20.X 9 = 2067040 := by
  decide +kernel

theorem overlap20_10 : sample 14 6 grid20.X 10 = 2075211 := by
  decide +kernel

end
end Theory.KitaevCut.RiseBits
