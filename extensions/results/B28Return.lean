import ProofAudit
import EnvelopeBound
import Interval98Bracket

/-!
# Restricting any positive density after a zero

Use only the first fifteen trial values. The new interval of exact zeros
replaces the final two trials. The left edge uses the lower bound at
0.460135. The trial estimates apply to the thermodynamic density directly.
-/

set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Theory.KitaevCut.Trial.Envelope
open Set KitaevLimit
open scoped Real
variable {p x : ℝ}

theorem tighter (hp : 0.460135 ≤ p) (hz : densityE p = 0) (hxp : x ∈ Icc p (1/2 : ℝ)) :
    densityE x < 0.000001474903125 := by
  have hx : x ∈ Icc 0 (1/2 : ℝ) := ⟨by linarith [hxp.1], hxp.2⟩
  have hb : p ∈ Icc 0 (1/2 : ℝ) := ⟨by linarith, hxp.1.trans hxp.2⟩
  suffices h : √(2*densityE x) < 687/400000 by
    nlinarith only [Real.sqrt_nonneg (2*densityE x), Real.sq_sqrt
      (show 0 ≤ 2*densityE x from mul_nonneg (by norm_num) (density_nonneg hx)), h]
  by_contra! large
  have l := (abs_le.mp (density_sqrt_compare hx hb)).2
  rw [hz, mul_zero, Real.sqrt_zero, mul_zero, sub_zero,
    abs_of_nonpos (sub_nonpos.mpr hxp.1), neg_sub] at l
  have h0 : 0.460135*(1+687/400000) ≤ x := by
    linarith only [l, mul_le_mul_of_nonneg_left large hb.1, hp]
  have h1 := advance hx large h0 (s := 16008/10^7) (by constructor <;> norm_num)
    (by norm_num) (by norm_num) V46095.result (by norm_num) (by norm_num)
  have h2 := advance hx large h1 (s := 14007/10^7) (by constructor <;> norm_num)
    (by norm_num) (by norm_num) V46115.result (by norm_num) (by norm_num)
  have h3 := advance hx large h2 (s := 10732/10^7) (by constructor <;> norm_num)
    (by norm_num) (by norm_num) V46150.result (by norm_num) (by norm_num)
  have h4 := advance hx large h3 (s := 9165/10^7) (by constructor <;> norm_num)
    (by norm_num) (by norm_num) V46200.result (by norm_num) (by norm_num)
  have h5 := advance hx large h4 (s := 2513/10^7) (by constructor <;> norm_num)
    (by norm_num) (by norm_num) V46300.result (by norm_num) (by norm_num)
  have h6 := advance hx large h5 (s := 3014/10^7) (by constructor <;> norm_num)
    (by norm_num) (by norm_num) V46400.result (by norm_num) (by norm_num)
  have h7 := advance hx large h6 (s := 2036/10^7) (by constructor <;> norm_num)
    (by norm_num) (by norm_num) V46500.result (by norm_num) (by norm_num)
  have h8 := advance hx large h7 (s := 1407/10^7) (by constructor <;> norm_num)
    (by norm_num) (by norm_num) V46615.result (by norm_num) (by norm_num)
  have h9 := advance hx large h8 (s := 909/10^7) (by constructor <;> norm_num)
    (by norm_num) (by norm_num) V46760.result (by norm_num) (by norm_num)
  have h10 := advance hx large h9 (s := 617/10^7) (by constructor <;> norm_num)
    (by norm_num) (by norm_num) V46910.result (by norm_num) (by norm_num)
  have h11 := advance hx large h10 (s := 446/10^7) (by constructor <;> norm_num)
    (by norm_num) (by norm_num) V47060.result (by norm_num) (by norm_num)
  have h12 := advance hx large h11 (s := 334/10^7) (by constructor <;> norm_num)
    (by norm_num) (by norm_num) V47210.result (by norm_num) (by norm_num)
  have h13 := advance hx large h12 (s := 258/10^7) (by constructor <;> norm_num)
    (by norm_num) (by norm_num) V47360.result (by norm_num) (by norm_num)
  have h14 := advance hx large h13 (s := 208/10^7) (by constructor <;> norm_num)
    (by norm_num) (by norm_num) V47510.result (by norm_num) (by norm_num)
  have h15 := advance hx large h14 (s := 157/10^7) (by constructor <;> norm_num)
    (by norm_num) (by norm_num) V47660.result (by norm_num) (by norm_num)
  have zero : densityE (500/1049) ≤ 0 := (Count.Interval98.zero le_rfl (by norm_num)).le
  have last := advance hx large h15 (s := 0) (by constructor <;> norm_num)
    (by norm_num) (by norm_num) zero (by norm_num) (by norm_num)
  have k := Count.Interval98.zero (by linarith only [last] : 500/1049 ≤ x) hx.2
  rw [k] at large
  norm_num at large

end Theory.KitaevCut.Trial.Envelope

#audit_theorem Theory.KitaevCut.Trial.Envelope.tighter
