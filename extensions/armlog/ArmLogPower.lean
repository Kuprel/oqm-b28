import ArmLogAll

/-! Polynomial height intervals require only logarithmic control of the relative slope. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Theory.KitaevCut.ArmLog
open ArmDrop Matrix Filter Set Join KitaevLimit Splice Theory.KitaevCut.Localization
open scoped Topology Real
noncomputable section

variable {n : ℕ} {t a r s p x y K c b : ℝ} {u v : Cube n → ℝ}
variable {H R : ℝ}

variable {L U : ℝ}
def size (n : ℕ) := ArmDrop.weight n
def power (n : ℕ) (x : ℝ) := (size n)^x

theorem pos (n : ℕ) : 0 < size n := weight_pos n

theorem tendsto_size : Tendsto size atTop atTop :=
  tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop

theorem low (hy : y < 1/2) (hc : 0 < c) :
    ∀ᶠ n in atTop, power n y ≤ c * √(size n) := by
  have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hy)).comp tendsto_size
  filter_upwards [h.eventually (Iio_mem_nhds hc)] with n hn
  change (size n) ^ (- (1/2 - y)) < c at hn
  rw [neg_sub,Real.rpow_sub (pos n),← Real.sqrt_eq_rpow] at hn
  exact (div_lt_iff₀ (Real.sqrt_pos.2 (pos n))).mp hn |>.le

theorem log_ratio (n : ℕ) (x y : ℝ) :
    Real.log (power n y / power n x) = (y-x)*Real.log (size n) := by
  unfold power
  rw [← Real.rpow_sub (pos n),Real.log_rpow (pos n)]

variable (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
include hp

theorem powers (h : ¬ ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0)
    (hx : 0 ≤ x) (hxy : x < y) (hy : y < 1/2) (hk : 0 < K) :
    ∀ᶠ n in atTop, falling n (power n x) (power n y) (K * Real.log (size n)) := by
  have hp' := sub_pos.mpr hxy
  obtain ⟨c,hc,he⟩ := simultaneous hp h (div_pos hk hp')
  filter_upwards [he,low hy hc,tendsto_size.eventually (eventually_gt_atTop 1)] with n hn hl h1
  have h2 : 1 ≤ power n x := Real.one_le_rpow (show 1 < size n from h1).le hx
  have h3 : power n x < power n y := Real.rpow_lt_rpow_of_exponent_lt h1 hxy
  have h4 := hn _ _ (zero_lt_one.trans_le h2) (by nlinarith) h3 hl
  rwa [log_ratio,← mul_assoc,div_mul_cancel₀ K hp'.ne'] at h4

theorem check (hx : 0 ≤ x) (hxy : x < y) (hy : y < 1/2) (hk : 0 < K)
    (h : ∃ᶠ n in atTop, ∀ t ∈ band, ∀ (w : Cube n → ℝ) z, Good (arm t n) w z →
      z ∈ Ioo (power n x) (power n y) → -(K * Real.log (size n))*z ≤ slope w) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  by_contra hf
  obtain ⟨n,hn,⟨t,ht,w,z,hw,hz,hs⟩,hsz⟩ :=
    (h.and_eventually ((powers hp hf hx hxy hy (add_pos hk zero_lt_one)).and
      (tendsto_size.eventually (eventually_gt_atTop 1)))).exists
  have hv := hn t ht w z hw hz
  have hpz : 0 < z := (Real.rpow_pos_of_pos (pos n) x).trans hz.1
  linarith only [hv,hs,mul_pos (Real.log_pos hsz) hpz]

end
end Theory.KitaevCut.ArmLog
