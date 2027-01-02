import LightWalkScale

/-! Normalization and the one-sided estimate at all later times. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.LightWalk
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Duo FirstHit
open Untouched
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
variable {a b c d r s t z y w h p q : ℝ}

def chance (s : ℝ) (n k : ℕ) := paths s n k / (factor s n ^ k * 2^(n+2))
def correction (s : ℝ) (n k : ℕ) :=
  evolve (slow s) (field s) n k ∅ / ((n+3:ℕ):ℝ)^k

theorem mass_eq (a : ℝ) (n k : ℕ) :
    chance (parameter a) n k = mass a n k / 2^(n+2) := by
  rw [chance,mass,div_div]

theorem chance_nonneg (hs : 0 ≤ s) (n k : ℕ) : 0 ≤ chance s n k := by
  have hp := factor_pos hs n
  exact div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    entries_pow (kernel_nonneg hs n) k i j) (by positivity)

theorem chance_zero (s : ℝ) (n : ℕ) : chance s n 0 = 1 := by
  have h : paths s n 0 = 2^(n+2) := by simp [← sum_fromAll,fromAll,states]
  rw [chance,h,pow_zero,one_mul,div_self (by positivity)]

theorem back_nonneg (hs : 0 ≤ s) (n k : ℕ) : 0 ≤ back s n k := by
  refine Finset.sum_nonneg fun v _ => ?_
  unfold fromOne
  rw [mulVec,dotProduct]
  exact Finset.sum_nonneg fun w _ =>
    mul_nonneg (entries_pow (kernel_nonneg hs n) k _ w) (Finset.sum_nonneg fun i _ => by
      split <;> norm_num)

theorem later (hs : 0 ≤ s) (n : ℕ) : Antitone (chance s n) := by
  apply antitone_nat_of_succ_le
  intro k
  have hp := factor_pos hs n
  have hz := mul_nonneg (show 0 ≤ (2:ℝ)^(n+2)*s^2 by positivity) (back_nonneg hs n k)
  have hd : paths s n (k+1) ≤ factor s n * paths s n k := by
    rw [balance hs]
    exact le_add_of_nonneg_right hz
  rw [chance,chance,pow_succ' _ k,mul_assoc]
  exact (div_le_div_of_nonneg_right hd (by positivity)).trans
    (le_of_eq (mul_div_mul_left _ _ hp.ne'))

theorem signed_chance (hs : 0 ≤ s) (n k : ℕ) :
    chance s n k = stay s ^ k *
      ((evolve (slow s) (field s) n k ∅ - evolve (slow s) (field s) n k Finset.univ) /
       ((n+3:ℕ):ℝ)^k) := by
  rw [chance,signed_paths hs,factor,stay,div_pow,mul_pow]
  field_simp

theorem short_chance (hs : 0 ≤ s) (hk : k < n+3) :
    chance s n k = stay s ^ k * correction s n k := by
  rw [signed_chance hs,sparse _ _ (Finset.univ : Mask n)
    (by simpa only [Finset.card_univ,Fintype.card_fin] using hk),sub_zero,correction]

theorem correction_lower (hs : 0 ≤ s) (n k : ℕ) : 1 ≤ correction s n k :=
  (one_le_div (by positivity)).mpr (empty_lower (slow_pos hs).le (field_nonneg hs) n k)

theorem short_lower (hs : 0 ≤ s) (hk : k < n+3) :
    stay s ^ k ≤ chance s n k := by
  rw [short_chance hs hk]
  exact le_mul_of_one_le_right (pow_nonneg (stay_pos hs).le _) (correction_lower hs n k)

theorem all_upper (hs : 0 ≤ s) (hr : 0 < r) (hk : k ≤ 2*m)
    (hm : (m:ℝ) ≤ r^2*(n+3:ℕ)) (hl : k ≤ l) :
    chance s n l ≤ (stay s * (1+2*field s*r))^k := by
  apply (later hs n hl).trans
  rw [signed_chance hs,mul_pow]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (stay_pos hs).le _)
  rw [div_le_iff₀ (by positivity),mul_comm]
  have hc := empty_upper (slow_pos hs).le (slow_le hs) (field_nonneg hs) hr hk hm
  unfold rate at hc
  rw [mul_pow] at hc
  exact (sub_le_self _ (evolve_nonneg (slow_pos hs).le (field_nonneg hs) _ _ _)).trans hc

end
end Theory.KitaevPauli.Ring.LightWalk
