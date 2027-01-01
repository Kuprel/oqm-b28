import RiseBitsTransfer
import RiseBitsN24

/-!
# The strict slope profile on cuts with 24 free bits
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
set_option Elab.async false

namespace Theory.KitaevCut.RiseBits
open CutBits
noncomputable section

theorem shape24 : Shape 24 := by
  refine from_blocks (k := 14) (c := 10) (V := grid24.Y) (R := grid24.J) (by decide) (by decide) scalar24 blocks24 radius24 ?_
  intro j hj
  change 2*j+1 < 24 at hj
  have top : j < 12 := by omega
  interval_cases j
  · rw [overlap24_0,overlap24_1]; decide
  · rw [overlap24_1,overlap24_2]; decide
  · rw [overlap24_2,overlap24_3]; decide
  · rw [overlap24_3,overlap24_4]; decide
  · rw [overlap24_4,overlap24_5]; decide
  · rw [overlap24_5,overlap24_6]; decide
  · rw [overlap24_6,overlap24_7]; decide
  · rw [overlap24_7,overlap24_8]; decide
  · rw [overlap24_8,overlap24_9]; decide
  · rw [overlap24_9,overlap24_10]; decide
  · rw [overlap24_10,overlap24_11]; decide
  · rw [overlap24_11,overlap24_12]; decide

end
end Theory.KitaevCut.RiseBits
