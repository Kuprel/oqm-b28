import AmplifiedTransition

/-!
# A cubic inequality for one adjacent flip

The constant 31/12 comes from a rational tangent to the cubic at the
critical point, rounded up so that the two remainders are positive.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Cubic
open Filter Matrix Join Set KitaevLimit _root_.Theory.KitaevCut.Localization Splice Boundary Susceptibility Amplified
open scoped Topology Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

theorem cubic (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ x^3 / 4 - 5*x*y^2 + 69/8*y^3 := by
  have e : 0 ≤ (x-31/12*y)^2*(x+31/6*y) := by positivity
  linarith only [e,show 0 ≤ x*y^2 by positivity,show 0 ≤ y^3 by positivity]

theorem monotone (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ (x^2-y^2)*(x-y) := by
  rw [sq_sub_sq]
  nlinarith only [mul_nonneg (add_nonneg hx hy) (sq_nonneg (x-y))]

theorem edge_root (hx : 0 ≤ x) (hy : 0 ≤ y) :
    4*(x^2*y+y^2*x) ≤
      1/4*((x^2-y^2)*(x-y)) + 69/8*(Real.sqrt x ^ 3*Real.sqrt y ^ 3) := by
  have e := cubic (add_nonneg hx hy) (Real.sqrt_nonneg (x*y))
  rw [Real.sqrt_mul hx] at e
  have h1 : (Real.sqrt x * Real.sqrt y)^2 = x*y := by
    rw [mul_pow,Real.sq_sqrt hx,Real.sq_sqrt hy]
  rw [h1,mul_pow] at e
  linarith only [e]

theorem pair_cubic (ht : 1/8 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (2*t+4)*(x^2*y+y^2*x) ≤
      2*t*(x^3+y^3) + 2*(4*(1+t)-3/16)*(Real.sqrt x ^ 3*Real.sqrt y ^ 3) := by
  have d := mul_nonneg (sub_nonneg.mpr ht) (monotone hx hy)
  have e := mul_nonneg (sub_nonneg.mpr ht)
    (show 0 ≤ Real.sqrt x ^ 3*Real.sqrt y ^ 3 by positivity)
  linarith only [edge_root hx hy,d,e]

end
end Theory.KitaevCut.Cubic
