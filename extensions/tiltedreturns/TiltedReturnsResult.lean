import TiltedReturnsCost

/-! A uniform error budget for all coefficients at a pair of weights. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.TiltedReturns
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Duo FirstHit Escape
open Returns hiding visits
open Insertions
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
open Polynomial

variable {s d : ℝ} {A B : Table n} {x y : Config n → ℝ}
variable {a b r t : ℝ}

def costAt (a b : ℝ) (n m : ℕ) :=
  extra a b n m / scaleAt a b ^ m + (1-1/scaleAt a b^m)*retMass 0 n m

theorem total_cost (hk : 0 < k) (ha : 0 ≤ a) (hb : 0 ≤ b) (he : k*(a-b)^2 ≤ 1)
    (hn : 256 ≤ n) (ht : k ≤ (n+3)^2) :
    (∑ m ∈ Finset.range k, costAt a b n m) ≤
    (36009*(a+b) + 128032*k*(a+b)^2)*(n+3:ℝ)^2 := by
  simp only [costAt,Finset.sum_add_distrib]
  have hm := marked_weight hk ha hb he hn ht
  rw [amount] at hm
  linarith only [hm,ordinary_weight ha hb hn ht]

theorem square_cost (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : 256 ≤ n) (hd : 1 ≤ d)
    (he : (n+3:ℝ)*(a+b) ≤ 1) (ht : (n+3:ℝ)^2*(a+b) ≤ 4*d) :
    (∑ m ∈ Finset.range ((n+3)^2), costAt a b n m) ≤ 2200000*d^2 := by
  have hj : (((n+3)^2:ℕ):ℝ)*(a-b)^2 ≤ 1 := by
    push_cast
    have h : (a-b)^2 ≤ (a+b)^2 := by nlinarith
    have h' := pow_le_pow_left₀ (show 0 ≤ (n+3:ℝ)*(a+b) by positivity) he 2
    rw [mul_pow,one_pow] at h'
    exact (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans h'
  have hh := total_cost (by positivity : 0 < (n+3)^2) ha hb hj hn le_rfl
  push_cast at hh
  have hp := pow_le_pow_left₀ (show 0 ≤ (n+3:ℝ)^2*(a+b) by positivity) ht 2
  have hd' : d ≤ d^2 := by nlinarith
  linarith only [hh,ht,hp,hd',sq_nonneg d]

end
end Theory.KitaevPauli.Ring.TiltedReturns
