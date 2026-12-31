import CrowdingReturn
import ZoomBracket

/-!
# A common lower bound on growth near the limiting coupling
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Cluster
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open scoped Real
variable {x y w d g M : ℝ}

theorem along (hr : 0 < r) (hx : 0 < x) (hx' : x ≤ 1) (n : ℕ) :
    x * growth n r ≤ growth n (x*r) := by
  obtain ⟨u,hu⟩ := witness n hr
  rw [← hit hr hu]
  refine le_trans ?_ (support (mul_pos hx hr) hu.unit)
  rw [mul_add,← mul_assoc]
  exact add_le_add_left (mul_le_of_le_one_left (zero_le_one.trans (mass_ge hu)) hx') _

theorem near_zero (hr : 0 < r) (hz : bulk r = 0) (n : ℕ) :
    (n:ℝ)*(2+r)^2 - 4 ≤ growth n r := by
  have he := Cascade.endpoint hr hz n
  have hs := sq_le_sq.mpr (he.trans (le_abs_self (2:ℝ)))
  unfold growth lead radius
  rw [Zoom.scalar]
  linarith only [hs,sq_nonneg (r-1)]

def price (n : ℕ) (a r h : ℝ) := Real.exp (-a*h) * growth n (r * Real.exp h)

theorem cost (n : ℕ) (a r h : ℝ) :
    price n a r h ≤ Zoom.profile a r h * (n:ℝ) + Zoom.edge a h r := by
  unfold price growth lead radius Zoom.profile Zoom.edge
  rw [Zoom.scalar]
  linarith only [mul_nonneg (Real.exp_pos (-a*h)).le
    (sq_nonneg (signed n (r * Real.exp h)))]

theorem cushion (hr : 0 < r) (hz : bulk r = 0)
    (hx : 0 < x) (hx' : x ≤ 1) (he : Zoom.profile a r h < x * (2+r)^2) :
    ∀ᶠ n in atTop, price n a r h < growth n (x*r) := by
  have hp := sub_pos.mpr he
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop ((Zoom.edge a h r + 4*x)/(x*(2+r)^2 - Zoom.profile a r h)))]
    with n hn
  have hb := (mul_le_mul_of_nonneg_left (near_zero hr hz n) hx.le).trans (along hr hx hx' n)
  linarith only [(div_lt_iff₀ hp).mp hn,hb,cost n a r h]

theorem prepare (hr : 0 < r) (hz : bulk r = 0)
    (ha : a < Zoom.rate r) (hb : Zoom.rate r < b) :
    ∃ w u v : ℝ, 0 < w ∧ w < r ∧ u < 0 ∧ 0 < v ∧
      ∀ᶠ n in atTop, price n a r u < growth n w ∧ price n b r v < growth n w := by
  obtain ⟨u,hu,h1⟩ := Zoom.left hr ha
  obtain ⟨v,hv,h2⟩ := Zoom.right hr hb
  have hj : 0 < (2+r)^2 := by positivity
  obtain ⟨x,hx,hx'⟩ := exists_between (show max 0
    (max (Zoom.profile a r u / (2+r)^2) (Zoom.profile b r v / (2+r)^2)) < 1 from
    max_lt zero_lt_one (max_lt ((div_lt_one hj).mpr h1) ((div_lt_one hj).mpr h2)))
  obtain ⟨hp,hq⟩ := max_lt_iff.mp hx
  obtain ⟨hl,hg⟩ := max_lt_iff.mp hq
  exact ⟨x*r,u,v,mul_pos hp hr,mul_lt_of_lt_one_left hr hx',hu,hv,
    (cushion hr hz hp hx'.le ((div_lt_iff₀ hj).mp hl)).and
      (cushion hr hz hp hx'.le ((div_lt_iff₀ hj).mp hg))⟩

end
end Theory.KitaevCut.Cluster
