import ArmLogCurve

/-! The logarithm of the height ratio controls a forced relative slope. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Theory.KitaevCut.ArmLog
open ArmDrop Matrix Filter Set Join KitaevLimit Splice Theory.KitaevCut.Localization
open scoped Topology Real
noncomputable section

variable {n : ℕ} {t a r s p x y K c b : ℝ} {u v : Cube n → ℝ}
variable {H R : ℝ}

variable {L U : ℝ}
theorem scale (hl : 0 < L) (hlt : L < U) : 0 < Real.log (U/L) :=
  Real.log_pos ((one_lt_div hl).mpr hlt)

theorem bounds (hl : 0 < L) (hlt : L < U) (hk : 0 < K) (ht : t < b)
    (hx : K * (b-t) < 1) :
    curve L (K * Real.log (U/L)) b t ∈ Ioo L U := by
  have hd := scale hl hlt
  unfold curve
  constructor
  · exact lt_mul_of_one_lt_right hl (Real.one_lt_exp_iff.mpr
      (mul_pos (mul_pos hk hd) (sub_pos.mpr ht)))
  · rw [mul_comm,← lt_div_iff₀ hl]
    have h : K * Real.log (U/L) * (b-t) < Real.log (U/L) := by
      linarith only [mul_lt_mul_of_pos_right hx hd]
    exact (Real.exp_lt_exp.mpr h).trans_eq (Real.exp_log (div_pos (hl.trans hlt) hl))

theorem window (ha : 0 < a) (hab : a < b) (hk : 0 < K) (hx : K * (b-a) < 1)
    (hu : Good (arm a n) u s) (hv : Good (arm b n) v r)
    (hl : 0 < L) (hlt : L < U) (hleft : U ≤ s) (hright : r < L) :
    ∃ t ∈ Ioo a b, ∃ w z, Good (arm t n) w z ∧
      z ∈ Ioo L U ∧ slope w ≤ -(K * Real.log (U/L))*z := by
  have h := (bounds hl hlt hk hab hx).2.trans_le hleft
  obtain ⟨t,ht,w,z,hw,hz,hg⟩ := touch ha hab hl hu hv h hright
  refine ⟨t,ht,w,z,hw,?_,hg⟩
  rw [hz]
  exact bounds hl hlt hk ht.2 ((mul_lt_mul_of_pos_left (sub_lt_sub_left ht.1 b) hk).trans hx)

theorem height (ha : 0 < a) (hh : 0 < bulk a) :
    ∃ c > 0, ∀ᶠ n in atTop, ∀ (w : Cube n → ℝ) z, Good (arm a n) w z →
      c * √(ArmDrop.weight n) < z := by
  obtain ⟨c,hc,hcl⟩ := exists_between (level_pos ha hh)
  have ht : Tendsto (fun n => a * (signal a n / √(ArmDrop.weight n))) atTop (𝓝 (level a)) :=
    (signal_limit ha).const_mul a
  refine ⟨c,hc,?_⟩
  filter_upwards [ht.eventually (Ioi_mem_nhds hcl)] with n hn
  intro w z hw
  rw [signed_signal ha hw]
  exact (lt_div_iff₀ (Real.sqrt_pos.mpr (weight_pos n))).mp (by
    rw [mul_div_assoc];exact hn)

end
end Theory.KitaevCut.ArmLog
