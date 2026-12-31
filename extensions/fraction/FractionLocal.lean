import EndpointTest
import TerminalTurn

/-!
# A lower spectral bound from pairs of configurations
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevPauli.Ring.Fraction
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Endpoint Terminal
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

def bias (b : Fin 2) : ℝ := if b=0 then -1 else 1

def piece (s : ℝ) (b : Fin 2) (x y : ℝ) := x*(idle s b*x + jump s b*y)

theorem piece_lower (hs : 0 ≤ s) (b : Fin 2) (x y : ℝ) :
    (1+s)*(bias b*x^2 + x*y) + (1+s)*(bias b*y^2 + y*x) ≤
      2*(piece s b x y + piece s b y x) := by
  unfold piece idle jump bias
  split
  · linarith only [mul_nonneg (by linarith : 0 ≤ 1+s) (sq_nonneg (x+y))]
  linarith only [sq_nonneg (x-y), mul_nonneg hs (sq_nonneg (x+y)),
    mul_nonneg hs (sq_nonneg x), mul_nonneg hs (sq_nonneg y)]

theorem crossing (b : Fin 2) (x y : ℝ) :
    -(10/7:ℝ)*(x^2+y^2) ≤ bias b*x^2+x*y + (bias (b+1)*y^2+y*x) := by
  fin_cases b <;> norm_num [bias]
  · linarith only [sq_nonneg (3*x+7*y),sq_nonneg y]
  linarith only [sq_nonneg (3*y+7*x),sq_nonneg x]

def contribution (s : ℝ) (v : Config n → ℝ) (i : Fin (n+3)) :=
  ∑ w, piece s (w.1 i) (v w) (v (turn i w))

def state (v : Config n → ℝ) (i : Fin (n+3)) :=
  ∑ w, bias (w.1 i) * (v w)^2

def link (v : Config n → ℝ) (i : Fin (n+3)) :=
  ∑ w, v w * v (turn i w)

theorem at_site (hs : 0 ≤ s) (v : Config n → ℝ) (i : Fin (n+3)) :
    (1+s)*(state v i + link v i) ≤ 2*contribution s v i := by
  let f (w : Config n) := (1+s)*(bias (w.1 i)*v w^2 + v w*v (turn i w))
  let g (w : Config n) := piece s (w.1 i) (v w) (v (turn i w))
  have he (w : Config n) : f w + f (turn i w) ≤ 2*(g w+g (turn i w)) := by
    simp only [f,g,turn_same,turn_twice]
    exact piece_lower hs _ _ _
  have h := Finset.sum_le_sum (s := Finset.univ) fun w _ => he w
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,turn_sum,turn_sum] at h
  have e : ∑ w, f w = (1+s)*(state v i + link v i) := by
    simp only [f,← Finset.mul_sum,Finset.sum_add_distrib,state,link]
  rw [e] at h
  change _ ≤ 2*∑ w, g w
  linarith only [h]

end
end Theory.KitaevPauli.Ring.Fraction
