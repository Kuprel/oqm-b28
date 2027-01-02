import RiseBitsTransfer
import RiseBitsN25

/-!
# The strict slope profile on cuts with 25 free bits
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
set_option Elab.async false

namespace Theory.KitaevCut.RiseBits
open CutBits
noncomputable section

theorem shape25 : Shape 25 := by
  refine from_blocks (k := 14) (c := 11) (V := grid25.Y) (R := grid25.J) (by decide) (by decide) scalar25 blocks25 radius25 ?_
  intro j hj
  change 2*j+1 < 25 at hj
  have top : j < 12 := by omega
  interval_cases j
  · rw [overlap25_0,overlap25_1]; decide
  · rw [overlap25_1,overlap25_2]; decide
  · rw [overlap25_2,overlap25_3]; decide
  · rw [overlap25_3,overlap25_4]; decide
  · rw [overlap25_4,overlap25_5]; decide
  · rw [overlap25_5,overlap25_6]; decide
  · rw [overlap25_6,overlap25_7]; decide
  · rw [overlap25_7,overlap25_8]; decide
  · rw [overlap25_8,overlap25_9]; decide
  · rw [overlap25_9,overlap25_10]; decide
  · rw [overlap25_10,overlap25_11]; decide
  · rw [overlap25_11,overlap25_12]; decide

end
end Theory.KitaevCut.RiseBits
