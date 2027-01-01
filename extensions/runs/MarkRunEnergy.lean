import MarkRunMass
import DuoTest

/-!
# The logarithmic cost of moving from a zero to another coupling
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.MarkRun
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Filter PathGap Central
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a r s t p q K x y α β d δ ε ξ η : ℝ}
variable {u v : Config n} {T : Finset (Fin (n+3))}

open Real Duo

theorem log_single (ha : α ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) :
    log (mass α n (steps n)) ≤ ((n+3:ℕ):ℝ) * (log 2 - 2*ringE α n) := by
  have h : root α n ≤ exp (root α n - 1) := by
    simpa only [sub_add_cancel] using add_one_le_exp (root α n-1)
  have he := (mass_bounds ha n (steps n)).2.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (root_nonneg ha n) h _) (by positivity))
  have hl := log_le_log (mass_pos' ha _ _) he
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_exp,steps,
    Nat.cast_pow,root] at hl
  apply hl.trans
  apply le_of_eq
  field_simp
  ring

theorem comparison (ha : α ∈ Icc (11/24:ℝ) (1/2)) (hz : densityE α = 0)
    (hb : β ∈ Ico α (1/2:ℝ))
    (h : ratio n (steps n) (index n α) ≤ exp ((steps n:ℝ)*d)*ratio n (steps n) (index n β)) :
    2*((n+3:ℕ):ℝ)^2*densityE β < 25*((n+3:ℕ):ℝ)+((n+3:ℕ):ℝ)^2*d := by
  have hx : 1-2*β ∈ Ioc (0:ℝ) (1/12) := ⟨by linarith [hb.2],by linarith [hb.1,ha.1]⟩
  have hg : β ∈ Ioo (0:ℝ) (1/2) := ⟨by linarith [hb.1,ha.1],hb.2⟩
  have ht := (start ha hz n).trans (mul_le_mul_of_nonneg_left h (by positivity))
  rw [← mul_assoc,index] at ht
  have hr := transfer hx ht (by positivity)
  rw [show (1-(1-2*β))/2 = β by ring,← mul_assoc,show (4:ℝ) = 2^2 by norm_num,← pow_mul,
    ← pow_add,show 2*(n+3)+32*(n+3) = 34*(n+3) by omega] at hr
  have hm := log_le_log (by norm_num) hr
  rw [log_one,log_mul (by positivity) (mass_pos' hg _ _).ne',
    log_mul (by positivity) (by positivity),log_pow,log_exp,steps,
    Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] at hm
  have hn : (0:ℝ) < ((n+3:ℕ):ℝ) := by positivity
  have hl := log_single hg n
  unfold steps at hl
  have he := (abs_le.mp (Theory.KitaevBlock.Tilt.quarter n (Ioo_subset_Icc_self hg))).1
  have hw := mul_le_mul_of_nonneg_left he hn.le
  have hs := mul_lt_mul_of_pos_left log_two_lt_d9 hn
  linarith only [hm,hl,hw,hs,hn]

end
end Theory.KitaevPauli.Ring.MarkRun
