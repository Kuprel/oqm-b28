import DuoRectangle
import TiltError

/-!
# The logarithmic weight and the energy of the ring
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Duo
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a r s t p q K x y α β d ξ η : ℝ}
variable {u v : Config n} {T : Finset (Fin (n+3))}

open Real

theorem score_mass (ha : α ∈ Ioo (0:ℝ) (1/2)) (n k : ℕ) :
    score n k (parameter α) (parameter α) =
      log (mass α n k) - k*log ((n+3:ℕ):ℝ) - 2*((n+2:ℕ):ℝ)*log 2 := by
  let s := parameter α
  have hs : 0 ≤ s := (parameter_pos ha).le
  change score n k s s = log (paths s n k / factor s n ^ k) - _ - _
  rw [score,free_axis s hs,← same_paths,← same_normal,
    log_div (free_pos hs hs n k).ne' (pow_pos (normal_pos hs hs n) _).ne',
    log_mul (pow_pos (normal_pos hs le_rfl n) _).ne' (by positivity),log_pow,log_pow,log_pow]
  rw [normal,normal,add_zero,mul_one,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)]
  ring

theorem mass_pos' (ha : α ∈ Ioo (0:ℝ) (1/2)) (n k : ℕ) : 0 < mass α n k := by
  have hs := (parameter_pos ha).le
  rw [mass,← same_paths]
  exact div_pos (free_pos hs hs n k) (pow_pos (factor_pos hs n) _)

theorem log_loss (ha : α ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) :
    log (mass α n ((n+3)^2)) ≤ ((n+3:ℕ):ℝ) * (log 2 - 2*ringE α n) := by
  have h : root α n ≤ exp (root α n - 1) := by
    simpa only [sub_add_cancel] using add_one_le_exp (root α n-1)
  have he := (mass_bounds ha n ((n+3)^2)).2.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (root_nonneg ha n) h _) (by positivity))
  have hl := log_le_log (mass_pos' ha _ _) he
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_exp,Nat.cast_pow,
    root] at hl
  apply hl.trans
  apply le_of_eq
  field_simp
  ring

theorem log_zero (ha : α ∈ Ioo (0:ℝ) (1/2)) (h : densityE α = 0) (n : ℕ) :
    -((n+3:ℕ):ℝ)*log 2 ≤ log (mass α n ((n+3)^2)) := by
  have he := (abs_le.mp (Theory.KitaevBlock.Tilt.quarter n (Ioo_subset_Icc_self ha))).2
  rw [h,mul_zero,sub_zero] at he
  have hv : 1/2 ≤ (root α n)^(n+3) := by
    have hv := one_add_mul_le_pow (show -2 ≤ root α n-1 by linarith [root_nonneg ha n]) (n+3)
    have hm : ((n+3:ℕ):ℝ)*(root α n-1) = -(2*ringE α n) := by rw [root]; field_simp; ring
    rw [hm,show 1+(root α n-1) = root α n by ring] at hv
    linarith
  have hl := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hv (n+3)
  rw [← pow_mul,← sq] at hl
  have ht := log_le_log (by positivity : (0:ℝ) < (1/2:ℝ)^(n+3))
    (hl.trans (mass_bounds ha n _).1)
  rw [log_pow,one_div,log_inv,mul_neg,← neg_mul] at ht
  exact ht

end
end Theory.KitaevPauli.Ring.Duo
