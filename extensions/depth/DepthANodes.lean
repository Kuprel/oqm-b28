import DepthAInterpolate
import W066Good
import W070Good
import N062Good
import N070Good

/-! Form the two interval endpoints from the exact matrix certificates.
Both interpolation steps include the quadratic correction. -/
set_option autoImplicit false
set_option maxRecDepth 100000
namespace Theory.KitaevCut.Count.DepthA
open Cert
variable {e : ℝ}

private def wlo : NumW := W066.depthaNum.intermediate W070.depthaNum (1/2)

private def whi : NumW := W070.depthaNum

theorem energy (lo : 17/250 ≤ e) (hi : e ≤ 7/100) : HeldW e E₀ w₁ w₂ d₀ := by
  have a := NodeW.of W066_good (by decide +kernel)
  have b := NodeW.of W070_good (by decide +kernel)
  have L : NodeW wlo := NodeW.intermediate a b (t := 1/2) (by norm_num) (by norm_num)
  have R : NodeW whi := b
  have pair : PairW whi wlo := by decide +kernel
  apply NodeW.between R L pair (by linarith)
  · rw [show wlo.e = 17/250 by decide +kernel]
    push_cast
    exact lo
  · rw [show whi.e = 7/100 by decide +kernel]
    push_cast
    exact hi

private def nlo : NumN := N062.depthaNum.intermediate N070.depthaNum (3/4)

private def nhi : NumN := N070.depthaNum

theorem noise (he : 0 < e) (lo : 17/250 ≤ e) (hi : e ≤ 7/100) : HeldN e he := by
  have a := NodeN.of N062_good (by decide +kernel) (by decide +kernel)
  have b := NodeN.of N070_good (by decide +kernel) (by decide +kernel)
  have L : NodeN nlo := NodeN.intermediate a b (t := 3/4) (by norm_num) (by norm_num)
  have R : NodeN nhi := b
  have pair : PairN nhi nlo := by decide +kernel
  apply NodeN.between R L pair he
  · rw [show nlo.e = 17/250 by decide +kernel]
    push_cast
    exact lo
  · rw [show nhi.e = 7/100 by decide +kernel]
    push_cast
    exact hi

end Theory.KitaevCut.Count.DepthA
