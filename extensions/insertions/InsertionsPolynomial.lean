import InsertionsMass

/-! The total ordinary mass and the first moment and marked remainder of the two-variable polynomials. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.Insertions
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Duo FirstHit Escape
open Returns hiding visits
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
open Polynomial

variable {s d : ℝ} {A B : Table n} {x y : Config n → ℝ}

theorem mass_upper (hn : 256 ≤ n) (hk : k ≤ (n+3)^2) :
    totalMass n k ≤ 200*(n+3:ℝ)+1 := by
  have ht : (k:ℝ) ≤ (n+3:ℝ)^2 := by exact_mod_cast hk
  have h : (k:ℝ)*floorError n ≤ 1 := by
    calc
      _ ≤ (n+3:ℝ)^2*floorError n := mul_le_mul_of_nonneg_right ht (floor_nn n)
      _ = 40*(n+3:ℝ)^4*(9/10:ℝ)^n := by rw [floorError];ring
      _ ≤ 1 := Escape.tail n hn
  rw [totalMass,total,div_le_iff₀ (by positivity)]
  linarith only [visits_bound n k, mul_le_mul_of_nonneg_left h (show 0 ≤ (n+3:ℝ) by positivity)]

theorem zero_eval (f : Two) : plug 0 0 f = cell f 0 0 := by
  change eval₂ (atOne 0) 0 f = _
  rw [eval₂_at_zero]
  change eval₂ (Nat.castRingHom ℝ) 0 _ = _
  rw [eval₂_at_zero]
  rfl

theorem marked_returns (hs : 0 ≤ s) (hk : 12*k*s ≤ 1) (hn : 256 ≤ n) (ht : k ≤ (n+3)^2) :
    (∑ j ∈ Finset.range k, (plug s s (ends n j) - cell (ends n j) 0 0) / (n+3:ℝ)^(j+1))
      ≤ 18005*s*(n+3:ℝ)^2 := by
  simpa only [ret_plug,zero_eval,sub_div] using marked_budget hs hk hn ht

theorem ordinary_returns (hn : 256 ≤ n) (ht : k ≤ (n+3)^2) :
    (∑ j ∈ Finset.range k, (j+1:ℝ)*(cell (ends n j) 0 0 / (n+3:ℝ)^(j+1)))
      ≤ 4001*(n+3:ℝ)^2 := by
  simpa only [ret_plug,zero_eval] using age_budget hn ht

end
end Theory.KitaevPauli.Ring.Insertions
