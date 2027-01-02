import QuadraticCountsBounds

/-! For a sufficiently large ring, the error is smaller than the increase in the main term. -/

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

theorem large (hp : 0 < m) (hn : 211200000*m^8 ≤ n+3) :
    256 ≤ n ∧ 4*m^2 ≤ n+3 := by
  have h : 1 ≤ m^2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h' : m^2 ≤ m^8 := Nat.pow_le_pow_right hp (by omega)
  omega

theorem gap (hp : 0 < m) (hn : 211200000*m^8 ≤ n+3) (hi : i ≤ m^2) :
    (2*(i:ℝ)+1)*slack m < totalMass n ((n+3)^2) := by
  have h0 : (1:ℝ) ≤ (m:ℝ)^2 := by
    exact_mod_cast (show 1 ≤ m^2 from Nat.one_le_iff_ne_zero.mpr (by positivity))
  have hi' : (i:ℝ) ≤ (m:ℝ)^2 := by exact_mod_cast hi
  have hn' : 211200000*(m:ℝ)^8 ≤ (n:ℝ)+3 := by exact_mod_cast hn
  have ht : 2*(i:ℝ)+1 ≤ 3*(m:ℝ)^2 := by linarith
  have he := mass_lower (show n+3 ≤ (n+3)^2 by nlinarith)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ht (show 0 ≤ slack m by
    unfold slack;positivity)) ?_
  rw [slack]
  linarith only [he,hn']

theorem gain_row (hp : 0 < m) (hn : 211200000*m^8 ≤ n+3) (hi : i ≤ m^2)
    (hj : 0 < j) (hj' : j ≤ m^2+1) :
    shortfall n ((n+3)^2) i j < shortfall n ((n+3)^2) (i+1) j := by
  obtain ⟨h0,h1⟩ := large hp hn
  have hl := uniform_bounds h0 hp h1 (show i ≤ m^2+1 by omega) hj'
  have hr := uniform_bounds h0 hp h1 (Nat.succ_le_succ hi) hj'
  refine lt_of_le_of_lt hl.2 (lt_of_lt_of_le ?_ hr.1)
  push_cast
  linarith only [mul_lt_mul_of_pos_right (gap hp hn hi) (show (0:ℝ) < j by positivity)]

theorem gain_column (hp : 0 < m) (hn : 211200000*m^8 ≤ n+3) (hj : j ≤ m^2)
    (hi : 0 < i) (hi' : i ≤ m^2+1) :
    shortfall n ((n+3)^2) i j < shortfall n ((n+3)^2) i (j+1) := by
  obtain ⟨h0,h1⟩ := large hp hn
  have hl := uniform_bounds h0 hp h1 hi' (show j ≤ m^2+1 by omega)
  have hr := uniform_bounds h0 hp h1 hi' (Nat.succ_le_succ hj)
  refine lt_of_le_of_lt hl.2 (lt_of_lt_of_le ?_ hr.1)
  push_cast
  linarith only [mul_lt_mul_of_pos_right (gap hp hn hj) (show (0:ℝ) < i by positivity)]

end
end Theory.KitaevPauli.Ring.QuadraticCounts
