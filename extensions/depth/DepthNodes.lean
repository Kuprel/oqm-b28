import DepthInterpolate
import W070Good
import W072Good
import N070Good
import N072Good

/-! Form the two interval endpoints from the exact matrix certificates.
Both interpolation steps include the quadratic correction. -/
set_option autoImplicit false
set_option maxRecDepth 100000
namespace Theory.KitaevCut.Count.Depth
open Cert
variable {e : ℝ}

private def wlo : NumW := W070.depthNum

private def whi : NumW := W070.depthNum.intermediate W072.depthNum (3/10)

theorem energy (lo : 7/100 ≤ e) (hi : e ≤ 353/5000) : HeldW e E₀ w₁ w₂ d₀ := by
  have a := NodeW.of W070_good (by decide +kernel)
  have b := NodeW.of W072_good (by decide +kernel)
  have L : NodeW wlo := a
  have R : NodeW whi := NodeW.intermediate a b (t := 3/10) (by norm_num) (by norm_num)
  have pair : PairW whi wlo := by decide +kernel
  apply NodeW.between R L pair (by linarith)
  · rw [show wlo.e = 7/100 by decide +kernel]
    push_cast
    exact lo
  · rw [show whi.e = 353/5000 by decide +kernel]
    push_cast
    exact hi

private def nlo : NumN := N070.depthNum

private def nhi : NumN := N070.depthNum.intermediate N072.depthNum (3/10)

theorem noise (he : 0 < e) (lo : 7/100 ≤ e) (hi : e ≤ 353/5000) : HeldN e he := by
  have a := NodeN.of N070_good (by decide +kernel) (by decide +kernel)
  have b := NodeN.of N072_good (by decide +kernel) (by decide +kernel)
  have L : NodeN nlo := a
  have R : NodeN nhi := NodeN.intermediate a b (t := 3/10) (by norm_num) (by norm_num)
  have pair : PairN nhi nlo := by decide +kernel
  apply NodeN.between R L pair he
  · rw [show nlo.e = 7/100 by decide +kernel]
    push_cast
    exact lo
  · rw [show nhi.e = 353/5000 by decide +kernel]
    push_cast
    exact hi

end Theory.KitaevCut.Count.Depth
