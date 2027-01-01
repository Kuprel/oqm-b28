import RiseBitsRadius
import CutGridN19

/-!
# Local signed overlap values on 19 free bits
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000000
set_option Elab.async false

namespace Theory.KitaevCut.RiseBits
open CutBits
noncomputable section

theorem radius19 : fits 14 5 grid19.Z = true := by
  decide +kernel

theorem overlap19_0 : sample 14 5 grid19.X 0 = 1062143 := by
  decide +kernel

theorem overlap19_1 : sample 14 5 grid19.X 1 = 1232927 := by
  decide +kernel

theorem overlap19_2 : sample 14 5 grid19.X 2 = 1428999 := by
  decide +kernel

theorem overlap19_3 : sample 14 5 grid19.X 3 = 1578122 := by
  decide +kernel

theorem overlap19_4 : sample 14 5 grid19.X 4 = 1697934 := by
  decide +kernel

theorem overlap19_5 : sample 14 5 grid19.X 5 = 1792290 := by
  decide +kernel

theorem overlap19_6 : sample 14 5 grid19.X 6 = 1864653 := by
  decide +kernel

theorem overlap19_7 : sample 14 5 grid19.X 7 = 1917254 := by
  decide +kernel

theorem overlap19_8 : sample 14 5 grid19.X 8 = 1951573 := by
  decide +kernel

theorem overlap19_9 : sample 14 5 grid19.X 9 = 1968517 := by
  decide +kernel

end
end Theory.KitaevCut.RiseBits
