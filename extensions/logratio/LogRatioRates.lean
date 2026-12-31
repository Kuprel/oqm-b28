import LogRatioMinimum

/-!
# The ground-state transformed jump rates
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.LogRatio
open Matrix Finset Set
open scoped Topology
noncomputable section

variable {m n i j k : ℕ} {a b r s t c p q K h z : ℝ}

variable {X : Type}
open Real

/-- A finite interval of commuting involutions with rates depending on the two
previous sites. The diagonal term includes the eigenvalue shift. -/
structure System (z : ℝ) (n : ℕ) (X : Type) where
  hz : 1 ≤ z
  E : ℕ → X → X
  w : ℕ → X → ℝ
  V : X → ℝ
  invol : ∀ i, i < n → ∀ x, E i (E i x) = x
  comm : ∀ i j, i < n → j < n → ∀ x, E i (E j x) = E j (E i x)
  lower : ∀ i x, 2 * exp (-3*z) ≤ w i x
  upper : ∀ i x, w i x ≤ 3
  factor : ∀ i x y, w i x ≤ exp (3*z) * w i y
  same : ∀ i j, i < n → j < n → j ≠ i+1 → j ≠ i+2 → ∀ x, w j (E i x) = w j x
  cost : ∀ i, i < n → ∀ x, V (E i x) - V x ≤ 8

namespace System
variable (S : System z n X) (u : X → ℝ)

/-- Coefficients of the generator after transforming by the positive eigenvector. -/
def Q (i : ℕ) (x : X) : ℝ := if i < n then S.w i x * (u (S.E i x) / u x) else 0

def grad (i : ℕ) (x : X) := log (u (S.E i x) / u x)

theorem wpos (i : ℕ) (x : X) : 0 < S.w i x := lt_of_lt_of_le (by positivity) (S.lower i x)

theorem outside (j : ℕ) (hj : n ≤ j) (x : X) : S.Q u j x = 0 := ite_eq_right (by omega)

theorem reverse (hi : i < n) (x : X) : S.grad u i (S.E i x) = -S.grad u i x := by
  rw [grad,grad,S.invol i hi,← log_inv, inv_div]

theorem cost_ratio (i : ℕ) (x y : X) : log (S.w i x / S.w i y) ≤ 3*z := by
  refine (log_le_iff_le_exp (div_pos (S.wpos i x) (S.wpos i y))).mpr ?_
  exact (div_le_iff₀ (S.wpos i y)).mpr (S.factor i x y)

variable (hu : ∀ x, 0 < u x)
include hu

theorem jump (hi : i < n) (x : X) : 0 < S.Q u i x := by
  rw [Q,ite_eq_left hi]
  exact mul_pos (S.wpos i x) (div_pos (hu _) (hu _))

theorem nn (i : ℕ) (x : X) : 0 ≤ S.Q u i x := by
  rcases lt_or_ge i n with h|h
  · exact (S.jump u hu h x).le
  · exact le_of_eq (S.outside u i h x).symm

theorem grad_log (hi : i < n) (x : X) :
    log (S.Q u i x) = log (S.w i x) + log (u (S.E i x)) - log (u x) := by
  rw [Q,ite_eq_left hi,log_mul (S.wpos i x).ne' (div_pos (hu _) (hu _)).ne',
    log_div (hu _).ne' (hu _).ne']
  ring

theorem grad_step (hi : i < n) (hj : j < n) (x : X) :
    S.grad u i (S.E j x) - S.grad u i x =
    log (S.Q u j (S.E i x)) - log (S.Q u j x) + log (S.w j x / S.w j (S.E i x)) := by
  rw [grad,grad, S.grad_log u hu hj,S.grad_log u hu hj, S.comm i j hi hj,
    log_div (hu _).ne' (hu _).ne', log_div (hu _).ne' (hu _).ne',
    log_div (S.wpos _ _).ne' (S.wpos _ _).ne']
  ring

theorem grad_self (hi : i < n) (x : X) :
    S.Q u i x * (S.grad u i (S.E i x) - S.grad u i x) ≤
    S.Q u i (S.E i x) - S.Q u i x + speed z * (S.grad u i x + 15*z) -
      21*z * S.Q u i x - 8 := by
  have h (y : X) : S.Q u i y = S.w i y * exp (S.grad u i y) := by
    rw [Q,ite_eq_left hi,grad,exp_log (div_pos (hu _) (hu _))]
  rw [h x,h (S.E i x),S.reverse u hi,S.same i i hi hi (by omega) (by omega)]
  exact self_step S.hz _ (S.lower i x) (S.upper i x)

end System

end
end Theory.KitaevCut.LogRatio
