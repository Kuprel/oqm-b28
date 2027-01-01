import RiseBitsTransfer
import RiseBitsN3
import RiseBitsN4
import RiseBitsN5
import RiseBitsN6
import RiseBitsN7
import RiseBitsN8
import RiseBitsN9
import RiseBitsN10
import RiseBitsN11
import RiseBitsN12
import RiseBitsN13
import RiseBitsN14
import RiseBitsN15
import RiseBitsN16

/-!
# The strict slope profile on cuts with 3 through 16 free bits
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
set_option Elab.async false

namespace Theory.KitaevCut.RiseBits
open CutBits
noncomputable section

theorem shape3 : Shape 3 := by
  refine from_one (by decide) (by decide) test3 radius3 ?_
  intro j hj
  change 2*j+1 < 3 at hj
  have top : j < 1 := by omega
  interval_cases j
  · rw [overlap3_0,overlap3_1]; decide

theorem shape4 : Shape 4 := by
  refine from_one (by decide) (by decide) test4 radius4 ?_
  intro j hj
  change 2*j+1 < 4 at hj
  have top : j < 2 := by omega
  interval_cases j
  · rw [overlap4_0,overlap4_1]; decide
  · rw [overlap4_1,overlap4_2]; decide

theorem shape5 : Shape 5 := by
  refine from_one (by decide) (by decide) test5 radius5 ?_
  intro j hj
  change 2*j+1 < 5 at hj
  have top : j < 2 := by omega
  interval_cases j
  · rw [overlap5_0,overlap5_1]; decide
  · rw [overlap5_1,overlap5_2]; decide

theorem shape6 : Shape 6 := by
  refine from_one (by decide) (by decide) test6 radius6 ?_
  intro j hj
  change 2*j+1 < 6 at hj
  have top : j < 3 := by omega
  interval_cases j
  · rw [overlap6_0,overlap6_1]; decide
  · rw [overlap6_1,overlap6_2]; decide
  · rw [overlap6_2,overlap6_3]; decide

theorem shape7 : Shape 7 := by
  refine from_one (by decide) (by decide) test7 radius7 ?_
  intro j hj
  change 2*j+1 < 7 at hj
  have top : j < 3 := by omega
  interval_cases j
  · rw [overlap7_0,overlap7_1]; decide
  · rw [overlap7_1,overlap7_2]; decide
  · rw [overlap7_2,overlap7_3]; decide

theorem shape8 : Shape 8 := by
  refine from_one (by decide) (by decide) test8 radius8 ?_
  intro j hj
  change 2*j+1 < 8 at hj
  have top : j < 4 := by omega
  interval_cases j
  · rw [overlap8_0,overlap8_1]; decide
  · rw [overlap8_1,overlap8_2]; decide
  · rw [overlap8_2,overlap8_3]; decide
  · rw [overlap8_3,overlap8_4]; decide

theorem shape9 : Shape 9 := by
  refine from_one (by decide) (by decide) test9 radius9 ?_
  intro j hj
  change 2*j+1 < 9 at hj
  have top : j < 4 := by omega
  interval_cases j
  · rw [overlap9_0,overlap9_1]; decide
  · rw [overlap9_1,overlap9_2]; decide
  · rw [overlap9_2,overlap9_3]; decide
  · rw [overlap9_3,overlap9_4]; decide

theorem shape10 : Shape 10 := by
  refine from_one (by decide) (by decide) test10 radius10 ?_
  intro j hj
  change 2*j+1 < 10 at hj
  have top : j < 5 := by omega
  interval_cases j
  · rw [overlap10_0,overlap10_1]; decide
  · rw [overlap10_1,overlap10_2]; decide
  · rw [overlap10_2,overlap10_3]; decide
  · rw [overlap10_3,overlap10_4]; decide
  · rw [overlap10_4,overlap10_5]; decide

theorem shape11 : Shape 11 := by
  refine from_one (by decide) (by decide) test11 radius11 ?_
  intro j hj
  change 2*j+1 < 11 at hj
  have top : j < 5 := by omega
  interval_cases j
  · rw [overlap11_0,overlap11_1]; decide
  · rw [overlap11_1,overlap11_2]; decide
  · rw [overlap11_2,overlap11_3]; decide
  · rw [overlap11_3,overlap11_4]; decide
  · rw [overlap11_4,overlap11_5]; decide

theorem shape12 : Shape 12 := by
  refine from_one (by decide) (by decide) test12 radius12 ?_
  intro j hj
  change 2*j+1 < 12 at hj
  have top : j < 6 := by omega
  interval_cases j
  · rw [overlap12_0,overlap12_1]; decide
  · rw [overlap12_1,overlap12_2]; decide
  · rw [overlap12_2,overlap12_3]; decide
  · rw [overlap12_3,overlap12_4]; decide
  · rw [overlap12_4,overlap12_5]; decide
  · rw [overlap12_5,overlap12_6]; decide

theorem shape13 : Shape 13 := by
  refine from_one (by decide) (by decide) test13 radius13 ?_
  intro j hj
  change 2*j+1 < 13 at hj
  have top : j < 6 := by omega
  interval_cases j
  · rw [overlap13_0,overlap13_1]; decide
  · rw [overlap13_1,overlap13_2]; decide
  · rw [overlap13_2,overlap13_3]; decide
  · rw [overlap13_3,overlap13_4]; decide
  · rw [overlap13_4,overlap13_5]; decide
  · rw [overlap13_5,overlap13_6]; decide

theorem shape14 : Shape 14 := by
  refine from_one (by decide) (by decide) test14 radius14 ?_
  intro j hj
  change 2*j+1 < 14 at hj
  have top : j < 7 := by omega
  interval_cases j
  · rw [overlap14_0,overlap14_1]; decide
  · rw [overlap14_1,overlap14_2]; decide
  · rw [overlap14_2,overlap14_3]; decide
  · rw [overlap14_3,overlap14_4]; decide
  · rw [overlap14_4,overlap14_5]; decide
  · rw [overlap14_5,overlap14_6]; decide
  · rw [overlap14_6,overlap14_7]; decide

theorem shape15 : Shape 15 := by
  refine from_one (by decide) (by decide) test15 radius15 ?_
  intro j hj
  change 2*j+1 < 15 at hj
  have top : j < 7 := by omega
  interval_cases j
  · rw [overlap15_0,overlap15_1]; decide
  · rw [overlap15_1,overlap15_2]; decide
  · rw [overlap15_2,overlap15_3]; decide
  · rw [overlap15_3,overlap15_4]; decide
  · rw [overlap15_4,overlap15_5]; decide
  · rw [overlap15_5,overlap15_6]; decide
  · rw [overlap15_6,overlap15_7]; decide

theorem shape16 : Shape 16 := by
  refine from_one (by decide) (by decide) test16 radius16 ?_
  intro j hj
  change 2*j+1 < 16 at hj
  have top : j < 8 := by omega
  interval_cases j
  · rw [overlap16_0,overlap16_1]; decide
  · rw [overlap16_1,overlap16_2]; decide
  · rw [overlap16_2,overlap16_3]; decide
  · rw [overlap16_3,overlap16_4]; decide
  · rw [overlap16_4,overlap16_5]; decide
  · rw [overlap16_5,overlap16_6]; decide
  · rw [overlap16_6,overlap16_7]; decide
  · rw [overlap16_7,overlap16_8]; decide

theorem through16 {n : ℕ} (hl : 3 ≤ n) (hu : n ≤ 16) : Shape n := by
  interval_cases n
  · exact shape3
  · exact shape4
  · exact shape5
  · exact shape6
  · exact shape7
  · exact shape8
  · exact shape9
  · exact shape10
  · exact shape11
  · exact shape12
  · exact shape13
  · exact shape14
  · exact shape15
  · exact shape16

end
end Theory.KitaevCut.RiseBits
