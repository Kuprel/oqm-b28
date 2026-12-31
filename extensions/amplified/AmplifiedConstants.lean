import AmplifiedPower

/-!
# One exponent from the eighth onward

The choice of strength depends only on the coupling. This includes
all parameters between the two established bounds on the first zero.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Amplified
open Filter Matrix Join Set KitaevLimit _root_.Theory.KitaevCut.Localization Splice Boundary Susceptibility
open scoped Topology Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

def boost (t : ℝ) := 1+17*t/16

theorem boost_pos (ht : 0 < t) : 0 < boost t := by unfold boost; positivity

theorem boost_gap (ht : 0 < t) : 0 < 1+2*t-boost t := by
  unfold boost
  linarith

theorem cap_le_nineteen (ht : 1/8 ≤ t) : cap t (boost t) ≤ 19 := by
  have hp : 0 < t := by linarith
  have g := boost_gap hp
  have b := boost_pos hp
  rw [cap,div_le_iff₀ (by positivity)]
  field_simp
  unfold offset boost
  nlinarith only [ht,sq_nonneg (t-1/8),mul_nonneg (sub_nonneg.mpr ht) hp.le]

theorem rate_le (ht : 1/8 ≤ t) : rate t (boost t) ≤ 544/689 := by
  have hp : 0 < t := by linarith
  unfold rate boost
  apply (div_le_iff₀ (by positivity)).mpr
  linarith

theorem growth_le (ht : 1/8 ≤ t) : growth t ≤ 17 := by
  have hp : 0 < t := by linarith
  unfold growth
  apply (div_le_iff₀ (by positivity)).mpr
  linarith

theorem twelfth_power (ht : 1/8 ≤ t) : growth t * rate t (boost t) ^ 12 ≤ 1 := by
  have hp : 0 < t := by linarith
  have h := rate_pos hp (boost_pos hp).le
  calc
    _ ≤ 17 * ((544:ℝ)/689)^12 := mul_le_mul (growth_le ht)
      (pow_le_pow_left₀ h.le (rate_le ht) _) (pow_nonneg h.le _) (by norm_num)
    _ ≤ 1 := by norm_num

theorem thirteenth_power (ht : 1/8 ≤ t) (n : ℕ) :
    (loss t n / 20) ^ 13 ≤ deficit t t n := by
  have hp : 0 < t := by linarith
  have h := absorb_power hp (boost_pos hp) (boost_gap hp)
    (cap_le_nineteen ht) (twelfth_power ht) n
  rw [show (1:ℝ)+19 = 20 by norm_num] at h
  exact h

theorem increment (ht : 1/8 ≤ t) (n : ℕ) :
    (loss t n / 20) ^ 26 ≤ total t (n+1) - total t n := by
  have hp : 0 < t := by linarith
  rw [show 26 = 13*2 by decide,pow_mul]
  apply le_trans _ (deficit_sq hp hp.le le_rfl n)
  exact pow_le_pow_left₀ (pow_nonneg (div_nonneg (loss_range hp n).1 (by norm_num)) _)
    (thirteenth_power ht n) _

end
end Theory.KitaevCut.Amplified
