import Envelope
import BandBracket
import V46095
import V46115
import V46150
import V46200
import V46300
import V46400
import V46500
import V46615
import V46760
import V46910
import V47060
import V47210
import V47360
import V47510
import V47660
import V47810
import V47960

/-! All possible returns to positive density stay below 1.5 × 10⁻⁶. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Theory.KitaevCut.Trial.Envelope
open Set KitaevLimit
open scoped Real
variable {p x : ℝ}

theorem upper (hx : x ∈ Icc 0 (1/2 : ℝ)) (large : 173/100000 ≤ √(2*densityE x))
    (h0 : 0.4601 * (1+173/100000) ≤ x) : False := by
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
  have h16 := advance hx large h15 (s := 122/10^7) (by constructor <;> norm_num)
    (by norm_num) (by norm_num) V47810.result (by norm_num) (by norm_num)
  have h17 := advance hx large h16 (s := 99/10^7) (by constructor <;> norm_num)
    (by norm_num) (by norm_num) V47960.result (by norm_num) (by norm_num)
  have zero : densityE (500/1039) ≤ 0 := (Count.Band.zero le_rfl (by norm_num)).le
  have last := advance hx large h17 (s := 0) (by constructor <;> norm_num)
    (by norm_num) (by norm_num) zero (by norm_num) (by norm_num)
  have k := Count.Band.zero (by linarith only [last] : 500/1039 ≤ x) hx.2
  rw [k] at large
  norm_num at large

private theorem finish (hx : x ∈ Icc 0 (1/2 : ℝ))
    (step : 173/100000 ≤ √(2*densityE x) → 0.4601*(1+173/100000) ≤ x) :
    densityE x < 29929/20000000000 := by
  have m : √(2*densityE x) < 173/100000 := lt_of_not_ge fun h => upper hx h (step h)
  nlinarith only [Real.sqrt_nonneg (2*densityE x), Real.sq_sqrt
    (show 0 ≤ 2*densityE x from mul_nonneg (by norm_num) (density_nonneg hx)), m]

theorem interval (hx : x ∈ Icc 0.460895973 (1/2 : ℝ)) :
    densityE x < 29929/20000000000 := by
  exact finish ⟨by linarith [hx.1],hx.2⟩ fun _ => by linarith only [hx.1]

theorem after_zero (hp : 0.4601 ≤ p) (hz : densityE p = 0) (hx : x ∈ Icc p (1/2 : ℝ)) :
    densityE x < 29929/20000000000 :=
  finish ⟨by linarith [hx.1],hx.2⟩ fun large => start hp hz hx large (by norm_num)

theorem first_zero (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (hx : x ∈ Icc p (1/2 : ℝ)) : densityE x < 3/2000000 := by
  obtain ⟨_,_,_,b,hb,lo,_⟩ := Count.Band.bracket
  have := hp.unique hb
  exact (after_zero (by linarith : 0.4601 ≤ p) hp.1.2 hx).trans (by norm_num)

end Theory.KitaevCut.Trial.Envelope

#audit_theorem Theory.KitaevCut.Trial.Envelope.advance
#audit_theorem Theory.KitaevCut.Trial.Envelope.upper
#audit_theorem Theory.KitaevCut.Trial.Envelope.interval
#audit_theorem Theory.KitaevCut.Trial.Envelope.after_zero
#audit_theorem Theory.KitaevCut.Trial.Envelope.first_zero
