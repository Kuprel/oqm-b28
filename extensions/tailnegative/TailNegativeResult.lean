import TailNegativeBoth
import TailNegativeSamples

/-!
# Certified sign reversal when conditioning on a fixed tail
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 512
namespace Theory.KitaevCut.TailNegative
open Matrix Finset Set KitaevLimit Theory.KitaevCut.Localization PackedCut Barrier CutBits Prefix
noncomputable section

variable {n j k i m c : ℕ} {p h a : ℤ} {t r x y : ℝ}

theorem positive : Positive 22 3 :=
  positive_of fits22
    first0_0
    first1_0 first1_1
    first2_0 first2_1 first2_2 first2_3
    first3_0 first3_1 first3_2 first3_3 first3_4 first3_5 first3_6 first3_7

theorem both : Opposite 22 3 4 slice := both_of counterexample positive reversal

end
end Theory.KitaevCut.TailNegative
