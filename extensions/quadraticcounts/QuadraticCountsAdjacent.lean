import QuadraticCountsGap

/-! Strict adjacent comparisons for growing squares at exactly the required time. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.QuadraticCounts
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Duo FirstHit Escape
open Returns hiding visits
open Insertions
open TiltedReturns
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
open Polynomial

variable {s d : ℝ} {A B : Table n} {x y : Config n → ℝ}
variable {a b r t : ℝ}

theorem strict_rows (hp : 0 < m) (hn : 211200000*m^8 ≤ n+3) (hi : i ≤ m^2)
    (hj : 0 < j) (hj' : j ≤ m^2+1) :
    ratio n ((n+3)^2) (i+1) j < ratio n ((n+3)^2) i j := by
  have h := gain_row hp hn hi hj hj'
  rw [shortfall,shortfall] at h
  linarith only [lt_of_mul_lt_mul_left h (sq_nonneg _)]

theorem strict_columns (hp : 0 < m) (hn : 211200000*m^8 ≤ n+3) (hj : j ≤ m^2)
    (hi : 0 < i) (hi' : i ≤ m^2+1) :
    ratio n ((n+3)^2) i (j+1) < ratio n ((n+3)^2) i j := by
  have h := gain_column hp hn hj hi hi'
  rw [shortfall,shortfall] at h
  linarith only [lt_of_mul_lt_mul_left h (sq_nonneg _)]

theorem fixed_counts (d : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ i ≤ d, ∀ j ≤ d, 0 < j →
      ratio n ((n+3)^2) (i+1) j < ratio n ((n+3)^2) i j ∧
      ratio n ((n+3)^2) j (i+1) < ratio n ((n+3)^2) j i := by
  refine ⟨211200000*(d+1)^8,?_⟩
  intro n hn i hi j hj h0
  have hp : 0 < d+1 := by omega
  have h : 211200000*(d+1)^8 ≤ n+3 := by omega
  have hd : d ≤ (d+1)^2 := by nlinarith
  exact ⟨strict_rows hp h (hi.trans hd) h0 (by omega),
    strict_columns hp h (hi.trans hd) h0 (by omega)⟩

end
end Theory.KitaevPauli.Ring.QuadraticCounts
