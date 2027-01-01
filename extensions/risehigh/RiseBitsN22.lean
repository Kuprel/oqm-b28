import RiseBitsRadius
import CutPlusN22

/-!
# Local signed overlap values on 22 free bits
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000000
set_option Elab.async false

namespace Theory.KitaevCut.RiseBits
open CutBits
noncomputable section

theorem radius22 : fits 14 8 grid22.Z = true := by
  decide +kernel

theorem overlap22_0 : sample 14 8 grid22.X 0 = 1155981 := by
  decide +kernel

theorem overlap22_1 : sample 14 8 grid22.X 1 = 1348082 := by
  decide +kernel

theorem overlap22_2 : sample 14 8 grid22.X 2 = 1570119 := by
  decide +kernel

theorem overlap22_3 : sample 14 8 grid22.X 3 = 1743178 := by
  decide +kernel

theorem overlap22_4 : sample 14 8 grid22.X 4 = 1885967 := by
  decide +kernel

theorem overlap22_5 : sample 14 8 grid22.X 5 = 2002596 := by
  decide +kernel

theorem overlap22_6 : sample 14 8 grid22.X 6 = 2096820 := by
  decide +kernel

theorem overlap22_7 : sample 14 8 grid22.X 7 = 2171156 := by
  decide +kernel

theorem overlap22_8 : sample 14 8 grid22.X 8 = 2227382 := by
  decide +kernel

theorem overlap22_9 : sample 14 8 grid22.X 9 = 2266737 := by
  decide +kernel

theorem overlap22_10 : sample 14 8 grid22.X 10 = 2290040 := by
  decide +kernel

theorem overlap22_11 : sample 14 8 grid22.X 11 = 2297757 := by
  decide +kernel

end
end Theory.KitaevCut.RiseBits
