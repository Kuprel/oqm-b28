import ArmMapCriterion

/-! Touching an exponential curve from above gives a relative slope bound. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Theory.KitaevCut.ArmLog
open ArmDrop Matrix Filter Set Join KitaevLimit Splice Theory.KitaevCut.Localization
open scoped Topology Real
noncomputable section

variable {n : ℕ} {t a r s p x y K c b : ℝ} {u v : Cube n → ℝ}
variable {H R : ℝ}

variable {L U : ℝ}
def curve (L K b x : ℝ) := L * Real.exp (K*(b-x))

theorem curve_cost (L K b x : ℝ) :
    cost K 0 x (curve L K b x ^ 2) = L^2 * Real.exp (2*K*b) := by
  rw [ArmDrop.cost,add_zero,curve,mul_pow,pow_two (Real.exp _),← Real.exp_add,mul_left_comm,
    ← Real.exp_add,show 2*K*x+(K*(b-x)+K*(b-x))=2*K*b by ring]

theorem touch (ha : 0 < a) (hab : a < b) (hl : 0 < L)
    (hu : Good (arm a n) u s) (hv : Good (arm b n) v r)
    (hleft : curve L K b a < s) (hright : r < L) :
    ∃ t ∈ Ioo a b, ∃ w z, Good (arm t n) w z ∧
      z = curve L K b t ∧ slope w ≤ -K*z := by
  have hc (x : ℝ) : 0 < curve L K b x := mul_pos hl (Real.exp_pos _)
  have he : curve L K b b = L := by simp [curve]
  have hr : r^2 < curve L K b b ^ 2 := by
    rw [he]
    exact pow_lt_pow_left₀ hright ((ha.trans hab).le.trans (signed_lower (ha.trans hab) hv))
      (by decide : 2 ≠ 0)
  obtain ⟨t,ht,w,z,hw,heq,hm⟩ := ArmBarrier.hit ha hab
    (g := fun x => curve L K b x ^ 2) (by unfold curve;fun_prop) hu hv
    (pow_lt_pow_left₀ hleft (hc a).le (by decide : 2 ≠ 0)) hr.le
  have hlt : t < b := by
    refine ht.2.lt_of_ne fun hx => ?_
    subst t
    have h := hw.least v
    rw [hv.unit,mul_one,at_point hv,heq] at h
    exact hr.not_ge h
  have hz := (ha.trans ht.1).trans_le (signed_lower (ha.trans ht.1) hw)
  have hv' : ∀ x ∈ Icc a t,
      cost K 0 t (z^2) ≤ cost K 0 x (q (arm x n) w) := by
    intro x hx
    rcases hx.2.eq_or_lt with rfl|hxt
    · rw [at_point hw]
    · rw [heq,curve_cost,← curve_cost L K b x]
      exact cost_mono _ _ _ (hm x ⟨hx.1,hxt⟩).le
  have h := steep (show t ∈ Ioc a t from ⟨ht.1,le_rfl⟩) hw le_rfl hv'
  refine ⟨t,⟨ht.1,hlt⟩,w,z,hw,(sq_eq_sq₀ hz.le (hc t).le).mp heq,?_⟩
  apply (mul_le_mul_iff_right₀ hz).mp
  linarith only [h]

end
end Theory.KitaevCut.ArmLog
