import RiseBitsTransfer
import RiseBitsProfile
import RiseBitsN17
import RiseBitsN18
import RiseBitsN19
import RiseBitsN20

/-!
# The strict slope profile on cuts with 17 through 20 free bits
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
set_option Elab.async false

namespace Theory.KitaevCut.RiseBits
open CutBits
noncomputable section

theorem shape17 : Shape 17 := by
  refine from_one (by decide) (by decide) test17 radius17 ?_
  intro j hj
  change 2*j+1 < 17 at hj
  have top : j < 8 := by omega
  interval_cases j
  · rw [overlap17_0,overlap17_1]; decide
  · rw [overlap17_1,overlap17_2]; decide
  · rw [overlap17_2,overlap17_3]; decide
  · rw [overlap17_3,overlap17_4]; decide
  · rw [overlap17_4,overlap17_5]; decide
  · rw [overlap17_5,overlap17_6]; decide
  · rw [overlap17_6,overlap17_7]; decide
  · rw [overlap17_7,overlap17_8]; decide

theorem shape18 : Shape 18 := by
  refine from_one (by decide) (by decide) test18 radius18 ?_
  intro j hj
  change 2*j+1 < 18 at hj
  have top : j < 9 := by omega
  interval_cases j
  · rw [overlap18_0,overlap18_1]; decide
  · rw [overlap18_1,overlap18_2]; decide
  · rw [overlap18_2,overlap18_3]; decide
  · rw [overlap18_3,overlap18_4]; decide
  · rw [overlap18_4,overlap18_5]; decide
  · rw [overlap18_5,overlap18_6]; decide
  · rw [overlap18_6,overlap18_7]; decide
  · rw [overlap18_7,overlap18_8]; decide
  · rw [overlap18_8,overlap18_9]; decide

theorem shape19 : Shape 19 := by
  refine from_blocks (k := 14) (c := 5) (V := grid19.Y) (R := grid19.J) (by decide) (by decide) scalar19 blocks19 radius19 ?_
  intro j hj
  change 2*j+1 < 19 at hj
  have top : j < 9 := by omega
  interval_cases j
  · rw [overlap19_0,overlap19_1]; decide
  · rw [overlap19_1,overlap19_2]; decide
  · rw [overlap19_2,overlap19_3]; decide
  · rw [overlap19_3,overlap19_4]; decide
  · rw [overlap19_4,overlap19_5]; decide
  · rw [overlap19_5,overlap19_6]; decide
  · rw [overlap19_6,overlap19_7]; decide
  · rw [overlap19_7,overlap19_8]; decide
  · rw [overlap19_8,overlap19_9]; decide

theorem shape20 : Shape 20 := by
  refine from_blocks (k := 14) (c := 6) (V := grid20.Y) (R := grid20.J) (by decide) (by decide) scalar20 blocks20 radius20 ?_
  intro j hj
  change 2*j+1 < 20 at hj
  have top : j < 10 := by omega
  interval_cases j
  · rw [overlap20_0,overlap20_1]; decide
  · rw [overlap20_1,overlap20_2]; decide
  · rw [overlap20_2,overlap20_3]; decide
  · rw [overlap20_3,overlap20_4]; decide
  · rw [overlap20_4,overlap20_5]; decide
  · rw [overlap20_5,overlap20_6]; decide
  · rw [overlap20_6,overlap20_7]; decide
  · rw [overlap20_7,overlap20_8]; decide
  · rw [overlap20_8,overlap20_9]; decide
  · rw [overlap20_9,overlap20_10]; decide

theorem through20 {n : ℕ} (hl : 3 ≤ n) (hu : n ≤ 20) : Shape n := by
  by_cases h : n ≤ 16
  · exact through16 hl h
  have hf : 17 ≤ n := by omega
  clear hl
  interval_cases n
  · exact shape17
  · exact shape18
  · exact shape19
  · exact shape20

end
end Theory.KitaevCut.RiseBits
