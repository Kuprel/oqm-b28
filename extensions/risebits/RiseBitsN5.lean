import RiseBitsRadius
import CutSeqResult

/-!
# Local signed overlap values on 5 free bits
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000000
set_option Elab.async false

namespace Theory.KitaevCut.RiseBits
open CutBits
noncomputable section

theorem radius5 : fits 5 0 (fun _ => packed5.Z) = true := by
  decide +kernel

theorem overlap5_0 : sample 5 0 (fun _ => packed5.X) 0 = 787378 := by
  decide +kernel

theorem overlap5_1 : sample 5 0 (fun _ => packed5.X) 1 = 857238 := by
  decide +kernel

theorem overlap5_2 : sample 5 0 (fun _ => packed5.X) 2 = 918918 := by
  decide +kernel

end
end Theory.KitaevCut.RiseBits
