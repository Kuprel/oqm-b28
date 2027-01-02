import QuadraticCountsRatio

/-! A common main term for the scaled shortfall at every pair in the square. -/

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

theorem indices (hn : 256 ≤ n) (hm : 4*m^2 ≤ n+3) (hi : i ≤ m^2+1) :
    i ≤ (n+3)^2 := by
  have h := enough_steps hn hm (Nat.le_refl (m^2))
  omega

theorem uniform_bounds (hn : 256 ≤ n) (hp : 0 < m) (hm : 4*m^2 ≤ n+3)
    (hi : i ≤ m^2+1) (hj : j ≤ m^2+1) :
    i*j*(totalMass n ((n+3)^2)-slack m) ≤ shortfall n ((n+3)^2) i j ∧
    shortfall n ((n+3)^2) i j ≤ i*j*(totalMass n ((n+3)^2)+slack m) := by
  cases i with
  | zero => simp [zero_left n (indices hn hm hj)]
  | succ i =>
    cases j with
    | zero => simp [zero_right n (indices hn hm hi)]
    | succ j =>
      have ie := indices hn hm hi
      have je := indices hn hm hj
      have it := enough_steps hn hm (Nat.le_of_succ_le_succ hi)
      have jt := enough_steps hn hm (Nat.le_of_succ_le_succ hj)
      have h0 := twin_pos (show i ≤ (n+3)^2-1 by omega) (show j ≤ (n+3)^2-1 by omega)
      have he := identity n (show i < (n+3)^2 by omega) (show j < (n+3)^2 by omega)
      obtain ⟨hl,hr⟩ := coefficient_bounds hn hp hm
        (Nat.le_of_succ_le_succ hi) (Nat.le_of_succ_le_succ hj)
      have h : 0 ≤ ((i+1:ℕ):ℝ)*(j+1:ℕ) := by positivity
      constructor
      · apply le_of_mul_le_mul_right _ h0
        rw [he,mul_assoc _ _ (twin _ _ _)]
        exact mul_le_mul_of_nonneg_left hl h
      · apply le_of_mul_le_mul_right _ h0
        rw [he,mul_assoc _ _ (twin _ _ _)]
        exact mul_le_mul_of_nonneg_left hr h

end
end Theory.KitaevPauli.Ring.QuadraticCounts
