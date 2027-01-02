import EscapeReturn

/-! Polynomial windows, including as many steps as the square of the ring size. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.Escape
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Duo FirstHit
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
open Polynomial

theorem tail (n : ℕ) (hn : 256 ≤ n) :
    40*(n+3:ℝ)^4*(9/10:ℝ)^n ≤ 1 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    push_cast
    rw [pow_succ (9/10:ℝ)]
    have ht : (256:ℝ) ≤ n := by exact_mod_cast hn
    have he := pow_le_pow_left₀
      (show 0 ≤ (n:ℝ)+1+3 by positivity)
      (show (n:ℝ)+1+3 ≤ (101/100)*((n:ℝ)+3) by linarith) 4
    rw [mul_pow] at he
    have hb := mul_le_mul_of_nonneg_right he (show 0 ≤ (9/10:ℝ)^n by positivity)
    linarith only [hb, ih]

theorem window (hn : 256 ≤ n) (hk : k ≤ (n+3)^2) :
    (k:ℝ)^2 * floorError n ≤ (n+3:ℝ)^2 := by
  have h : (k:ℝ) ≤ (n+3:ℝ)^2 := by exact_mod_cast hk
  calc
    _ ≤ ((n+3:ℝ)^2)^2 * floorError n :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h _) (floor_nn n)
    _ = (n+3:ℝ)^2 * (40*(n+3:ℝ)^4*(9/10:ℝ)^n) := by rw [floorError];ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (tail n hn)

theorem square_bound (hn : 256 ≤ n) (hk : k ≤ (n+3)^2) :
    visits 0 n k ⬝ᵥ visits 0 n k ≤ 4001*(n+3:ℝ)^3 := by
  linarith only [norm_bound n k,mul_le_mul_of_nonneg_left (window hn hk)
    (show 0 ≤ (n+3:ℝ) by positivity)]

end
end Theory.KitaevPauli.Ring.Escape
