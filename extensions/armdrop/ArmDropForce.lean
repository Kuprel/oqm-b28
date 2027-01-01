import ArmDropSlope

/-! A large eigenvalue and a steep slope occur together. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Theory.KitaevCut.ArmDrop
open Matrix Filter Set Join KitaevLimit Splice Theory.KitaevCut.Localization
open scoped Topology Real
noncomputable section

variable {n : ℕ} {t a r s p x y K c b : ℝ} {u v : Cube n → ℝ}

theorem force (hu : Good (arm t n) u s) (ht : 0 < t) (hc : 0 < c) (hk : 1 ≤ K)
    (h : s*slope u + K*(s^2+c*weight n) ≤ 0) :
    c * √(weight n) < s ∧ slope u < -K*s := by
  have hn := weight_pos n
  have hs := ht.trans_le (signed_lower ht hu)
  have hp : 0 < K := by linarith
  have he : K*s^2 + c*weight n ≤ -(s*slope u) := by
    linarith only [h,mul_le_mul_of_nonneg_right hk (show 0 ≤ c * weight n by positivity)]
  have hl : -slope u ≤ √(weight n) :=
    Real.le_sqrt_of_sq_le (by rw [neg_sq]; exact slope_sq hu.unit)
  constructor
  · apply (mul_lt_mul_iff_left₀ (Real.sqrt_pos_of_pos hn)).mp
    rw [mul_assoc,Real.mul_self_sqrt hn.le]
    linarith only [he,mul_pos hp (sq_pos_of_pos hs),mul_le_mul_of_nonneg_left hl hs.le]
  · apply (mul_lt_mul_iff_right₀ hs).mp
    linarith only [he,mul_pos hc hn]

theorem finite (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) (hk : 1 ≤ K)
    (hu : Good (arm a n) u s) (hv : Good (arm b n) v r)
    (hd : cost K (c*weight n) b (r^2) < cost K (c*weight n) a (s^2)) :
    ∃ t ∈ Ioc a b, ∃ w z, Good (arm t n) w z ∧
      c * √(weight n) < z ∧ slope w < -K*z := by
  obtain ⟨t,ht,w,z,hw,hm⟩ := drop ha hab hu hv hd
  have hn := weight_pos n
  exact ⟨t,ht,w,z,hw,force hw (ha.trans ht.1) hc hk (steep ht hw (by positivity) hm)⟩

end
end Theory.KitaevCut.ArmDrop
