import RenewalLower

/-!
# Numerical conditions in the two parity tests

A scalar completion of squares converts the even form into the
constant used to solve every finite tested equation. The odd form
also allows a penalty bounded by the squared norm of the multiplier.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Galerkin
noncomputable section

/-- The fields specify the two bounds on the right multiplier, overlap
error, coefficient of the left multiplier, remaining coercivity and
the cost of changing the bounded part of the derivative. -/
structure Row where
  m : ℝ
  P : ℝ
  d : ℝ
  η : ℝ
  g : ℝ
  K : ℝ

def Row.mu (a : Row) := a.g - a.η*a.d^2*(1/a.m-1/a.P)/4

def Row.cost (a : Row) (M : ℝ) := 1/M + a.K + a.η*a.d/a.P

structure Ready (a : Row) (M : ℝ) : Prop where
  inv : 0 < M
  top : 0 < a.P
  eta : 0 < a.η
  positive : 0 < a.g
  safe : a.cost M ^ 2 ≤ 4*(a.η/a.P)*a.mu

variable {a : Row} {M x k p z b l t c y s C : ℝ}

/-- Here z pairs the multiplier with the overlap error. The other scalars
record the quadratic completion. Only the difference b-l matters. -/
structure Overlap (a : Row) (x k p : ℝ) : Prop where
  bound : ∃ z b l t : ℝ, z ≤ k*a.d*x ∧ t ≤ a.d^2*x^2*(1/a.m-1/a.P) ∧
    0 ≤ 4*b-4*l+t ∧ p = (k^2-z)/a.P + b-l

theorem Overlap.pair (ha : Overlap a x k p) (hp : 0 < a.P) :
    (k^2-k*a.d*x)/a.P-a.d^2*x^2*(1/a.m-1/a.P)/4 ≤ p := by
  obtain ⟨z,b,l,t,hz,ht,hb,rfl⟩ := ha.bound
  have h := div_le_div_of_nonneg_right (sub_le_sub_left hz (k^2)) hp.le
  linarith

theorem Ready.square (ha : Ready a M) (x k : ℝ) :
    a.cost M * k*x ≤ (a.η/a.P)*k^2 + a.mu*x^2 := by
  let v := a.η/a.P
  have hv : 0 < v := div_pos ha.eta ha.top
  have h := mul_le_mul_of_nonneg_right ha.safe (sq_nonneg x)
  apply le_of_mul_le_mul_left _ (show 0 < 4*v by positivity)
  change a.cost M ^ 2 * x^2 ≤ 4*v*a.mu*x^2 at h
  change 4*v*(a.cost M*k*x) ≤ 4*v*(v*k^2+a.mu*x^2)
  linarith [sq_nonneg (2*v*k-a.cost M*x)]

theorem Ready.even (ha : Ready a M) (hk : 0 < k) (hov : Overlap a x k p)
    (hmain : a.g*x^2 ≤ y-a.η*p)
    (hchange : y ≤ s + a.K*k*x) (htest : s ≤ k*c) : x ≤ M*c := by
  have hv := mul_le_mul_of_nonneg_left (hov.pair ha.top) ha.eta.le
  have hw := ha.square x k
  unfold Row.cost Row.mu at hw
  have h : k*x/M ≤ k*c := by
    simp only [div_eq_mul_inv] at hv hw ⊢
    linarith
  have h' := (div_le_iff₀ ha.inv).mp h
  apply le_of_mul_le_mul_left _ hk
  linarith

theorem odd_cost (hg : 0 < a.g) (hx : 0 < x) (hj : 1 ≤ y)
    (hc : 0 ≤ C) (hb : 0 ≤ b) (h : a.g*x^2 ≤ b*(C*y*x+b)) :
    x ≤ ((C+1)/a.g+1)*y*b := by
  have hv : 0 < (C+1)/a.g := div_pos (by linarith) hg
  have hp : 0 ≤ y*b := mul_nonneg (by linarith) hb
  have hby := le_mul_of_one_le_left hb hj
  by_cases hxb : x ≤ b
  · apply le_trans (hxb.trans hby)
    rw [mul_assoc]
    exact le_mul_of_one_le_left hp (by linarith)
  have hbx : b ≤ y*x :=
    (le_of_not_ge hxb).trans (le_mul_of_one_le_left hx.le hj)
  have hh : a.g*x^2 ≤ (C+1)*(y*b)*x := by
    linarith [mul_le_mul_of_nonneg_left hbx hb]
  have hk : a.g*x ≤ (C+1)*(y*b) := by
    apply le_of_mul_le_mul_right _ hx
    linarith
  have hq : x ≤ (C+1)/a.g * (y*b) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hg, mul_comm x]
    exact hk
  rw [mul_assoc, _root_.add_mul, one_mul]
  exact hq.trans (le_add_of_nonneg_right hp)

end
end Theory.KitaevCut.Renewal.Galerkin
