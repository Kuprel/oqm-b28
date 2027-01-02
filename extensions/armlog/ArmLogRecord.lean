import ArmLogPair

/-! A failure would force records in the relative slope after subtracting any logarithmic cost. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Theory.KitaevCut.ArmLog
open ArmDrop Matrix Filter Set Join KitaevLimit Splice Theory.KitaevCut.Localization
open scoped Topology Real
noncomputable section

variable {n : ℕ} {t a r s p x y K c b : ℝ} {u v : Cube n → ℝ}
variable {H R : ℝ}

variable {L U : ℝ}
def event (n : ℕ) (x y K R : ℝ) := falling n (power n x) (power n y)
  (R + K * Real.log (size n))

theorem lower (hx : 0 ≤ x) (hk : 0 < K) (hR : 0 < R)
    (h : event n x y K R) : R < √(size n) := by
  obtain ⟨t,ht,w,z,hw,hz,hs⟩ := h
  have hm : 1 ≤ size n := le_add_of_nonneg_left (by positivity : 0 ≤ (n:ℝ))
  have hl : 1 < z := (Real.one_le_rpow hm hx).trans_lt hz.1
  have hn : -slope w ≤ √(size n) :=
    Real.le_sqrt_of_sq_le (by rw [neg_sq];exact slope_sq hw.unit)
  have h1 : 0 ≤ K * Real.log (size n) := mul_nonneg hk.le (Real.log_nonneg hm)
  have h2 : R < (R + K * Real.log (size n))*z :=
    (le_add_of_nonneg_right h1).trans_lt (lt_mul_of_one_lt_right (by linarith) hl)
  linarith only [h2,hs,hn]

variable (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
include hp

theorem arbitrary (h : ¬ ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0)
    (hx : 0 ≤ x) (hxy : x < y) (hy : y < 1/2) (hk : 0 < K) (R : ℝ) :
    ∃ n, event n x y K R := by
  have ht := Real.tendsto_log_atTop.comp tendsto_size
  obtain ⟨n,⟨t,ht',w,z,hw,hz,hs⟩,hl⟩ :=
    ((powers hp h hx hxy hy (add_pos hk zero_lt_one)).and
      (ht.eventually (eventually_gt_atTop R))).exists
  have hl' : R < Real.log (size n) := hl
  refine ⟨n,t,ht',w,z,hw,hz,hs.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by linarith) ((Real.rpow_pos_of_pos (pos n) x).trans hz.1).le

theorem record (h : ¬ ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0)
    (hx : 0 ≤ x) (hxy : x < y) (hy : y < 1/2) (hk : 0 < K) (R : ℝ) :
    ∃ n, event n x y K R ∧ ∀ m < n, ¬ event m x y K R := by
  classical
  have he := arbitrary hp h hx hxy hy hk R
  exact ⟨Nat.find he,Nat.find_spec he,fun m hm => Nat.find_min he hm⟩

end
end Theory.KitaevCut.ArmLog
