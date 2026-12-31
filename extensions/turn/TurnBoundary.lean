import TurnSize

/-!
# A bound for the sum of three overlaps at the left end
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Turn
open Matrix Filter Set KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q₀ K x y z ε α β : ℝ}

/-- The last two terms use the first flip and first pair flip on the shorter chain. -/
def boundary (u : Cube n → ℝ) (v : Cube (n+1) → ℝ) : ℝ :=
  u ⬝ᵥ added v + u ⬝ᵥ (T n *ᵥ kept v) + u ⬝ᵥ (J n *ᵥ added v)

variable {u : Cube n → ℝ} {v : Cube (n+1) → ℝ}

theorem boundary_pos (ht : 0 < t) (hr : 0 < r) (hu : Good (D t n) u 0)
    (hv : Good (D r (n+1)) v 0) : 0 < boundary u v := by
  rw [boundary]
  linarith only [added_pos ht hr hu hv,t_nonneg ht hu hv,j_nonneg ht hu hv]

theorem scalar_bound (hr : 0 < r) (hr' : r ≤ 1) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hy : r*a ≤ y) (hh : r*b + 2*c ≤ 2*(1+r)*a + y) :
    r^2*(a+b+c) ≤ 6*y := by
  have hp := (mul_nonneg hr.le ha).trans hy
  calc
    _ ≤ r*(r*a+r*b+2*c) := by
      nlinarith only [mul_nonneg hr.le (mul_nonneg (show 0 ≤ 2-r by linarith) hc)]
    _ ≤ r*(r*a+2*(1+r)*a+y) := by
      exact mul_le_mul_of_nonneg_left (by linarith only [hh]) hr.le
    _ = (2+3*r)*(r*a)+r*y := by ring
    _ ≤ (2+3*r)*y+r*y := by gcongr
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hr' hp]

theorem boundary_bound (ht : 0 < t) (htr : t < r) (hr : r ≤ 1)
    (hu : Good (D t n) u 0) (hv : Good (D r (n+1)) v 0) :
    r^2 * boundary u v ≤ 6*(r-t)*weight n := by
  rw [boundary,mul_assoc]
  exact scalar_bound (ht.trans htr) hr (added_pos ht (ht.trans htr) hu hv).le (j_nonneg ht hu hv)
    (added_bound ht htr hu hv) (other_bound ht htr hu hv)

end
end Theory.KitaevCut.Turn
