import ModalPeak

/-!
# Controlling the logarithmic change in the maximal summand
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Modal
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Filter PathGap Central MarkRun Real
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a r s t p q K x y α β d h g z w v δ ε ξ η : ℝ}
variable {u : Config n} {T : Finset (Fin (n+3))}

theorem Peak.log_upper (P : Peak n j x) (H : Contact a x g) (hy : y ∈ Icc a (1/12:ℝ)) :
    log (scaled n j y) - log (scaled n j x) ≤
      (steps n:ℝ)*g*(y-x)+5*((n+3:ℕ):ℝ) := by
  have hp := scaled_pos (show x ∈ Ioc (0:ℝ) (1/12) from
    ⟨H.left.trans H.inner.1,H.inner.2.le⟩) P.mem
  have hq := scaled_pos (show y ∈ Ioc (0:ℝ) (1/12) from
    ⟨H.left.trans_le hy.1,hy.2⟩) P.mem
  have hl := log_le_log hq (P.compare H hy)
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) hp.ne',log_pow,log_pow,log_pow,log_exp,
    show (4:ℝ) = 2^2 by norm_num,log_pow,Nat.cast_ofNat] at hl
  have hn : (0:ℝ) < ((n+3:ℕ):ℝ) := by positivity
  have hw : (steps n:ℝ)*(2/((n+3:ℕ):ℝ)) = 2*((n+3:ℕ):ℝ) := by
    rw [steps,Nat.cast_pow]
    field_simp
  linarith only [hl,hw,mul_lt_mul_of_pos_left log_two_lt_d9 hn,hn]

theorem log_scaled (hx : x ∈ Ioc (0:ℝ) (1/12)) (hj : j ≤ steps n) :
    log (scaled n j x) = log ((count n (steps n) j:ℝ) / ((n+3:ℕ):ℝ)^steps n) +
      (j:ℝ)*log x + (2*(steps n:ℝ)-j)*log (1-x) := by
  have h0 := positive n hj
  have h1 := hx.1
  have h2 : 0 < 1-x := by linarith [hx.2]
  rw [scaled,profile,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,
    Nat.cast_sub (trials_ge hj),trials,Nat.cast_mul,Nat.cast_ofNat,add_assoc]

theorem log_diff (hx : 0 < x) (hy : 0 < y) : (y-x)/y ≤ log y - log x := by
  have h := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hx.ne' hy.ne'] at h
  rw [sub_div,div_self hy.ne']
  linarith only [h]

theorem log_lower (hx : x ∈ Ioc (0:ℝ) (1/12)) (hy : y ∈ Ioc (0:ℝ) (1/12))
    (hj : j ≤ steps n) :
    (y-x)*((j:ℝ)-2*(steps n:ℝ)*y) ≤
      (log (scaled n j y) - log (scaled n j x))*(y*(1-y)) := by
  have hu : 0 < 1-y := by linarith [hy.2]
  have hv : 0 < 1-x := by linarith [hx.2]
  have hh := log_diff hx.1 hy.1
  have hf := log_diff hv hu
  rw [div_le_iff₀ hy.1] at hh
  rw [div_le_iff₀ hu] at hf
  have h0 : 0 ≤ 2*(steps n:ℝ)-j := sub_nonneg.mpr (by exact_mod_cast
    (show j ≤ 2*steps n by omega))
  rw [log_scaled hy hj,log_scaled hx hj]
  have hp := hy.1
  linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ (j:ℝ)*(1-y) by positivity),
    mul_le_mul_of_nonneg_right hf (show 0 ≤ (2*(steps n:ℝ)-j)*y by positivity)]

end
end Theory.KitaevPauli.Ring.Modal
