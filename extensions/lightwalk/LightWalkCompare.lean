import LightWalkSurvival

/-! Strict order in the walk parameter for a proportional range of lengths. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.LightWalk
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Duo FirstHit
open Untouched
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
variable {a b c d r s t z y w h p q : ℝ}

theorem relative_chance (ht : 0 ≤ t) (hst : t < s) (hr : 0 < r) (hk : k ≤ 2*m)
    (hm : (m:ℝ) ≤ r^2*(n+3:ℕ)) (hn : k < n+3) :
    chance s n k ≤ (stay s + (4*r/s)*(stay t - stay s))^k * correction t n k := by
  have hs := ht.trans hst.le
  have hp := stay_pos hs
  have hx := relative_field ht hst hr hk hm
  have hu := part_nonneg ht hst
  have hd := field_nonneg hs
  have hc := correction_lower ht n k
  rw [short_chance hs hn]
  calc
    _ ≤ stay s^k * ((1+part s t*(4*field s*r))^k * correction t n k) := by
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hp.le _)
      rw [correction,correction,← mul_div_assoc]
      exact div_le_div_of_nonneg_right hx (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc,← mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (scaled_gain ht hst hr) k) (zero_le_one.trans hc)

theorem strict (ht : 0 ≤ t) (hst : t < s) (h0 : 0 < k) (hk : k ≤ 2*m)
    (hm : 16*(m:ℝ) < s^2*(n+3:ℕ)) (hn : k < n+3) :
    chance s n k < chance t n k := by
  let r := Real.sqrt ((m:ℝ)/(n+3:ℕ))
  have hp : 0 < m := by omega
  have hr : 0 < r := by unfold r; positivity
  have he : r^2*((n+3:ℕ):ℝ) = m := by
    rw [show r^2 = (m:ℝ)/(n+3:ℕ) by unfold r; rw [Real.sq_sqrt (by positivity)],
      div_mul_cancel₀ _ (by positivity)]
  have hs := ht.trans_lt hst
  have hl : 4*r < s := by
    by_contra! h'
    have hb := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le h' 2)
      (show 0 ≤ ((n+3:ℕ):ℝ) by positivity)
    linarith only [he,hb,hm]
  have hu := relative_chance ht hst hr hk he.ge hn
  refine lt_of_le_of_lt hu ?_
  rw [short_chance ht hn]
  have hp' := stay_pos hs.le
  have hg := sub_pos.mpr (stay_lt ht hst)
  exact mul_lt_mul_of_pos_right
    (pow_lt_pow_left₀ (scaled_strict ht hst hl) (by positivity) h0.ne')
    (lt_of_lt_of_le one_pos (correction_lower ht n k))

theorem half_decay (hs : 0 < s) (hk : k ≤ 2*m)
    (hm : 16*(m:ℝ) ≤ s^2*(n+3:ℕ)) (hl : k ≤ l) :
    chance s n l ≤ (1-(s/(1+s))^2/2)^k := by
  have hv : (m:ℝ) ≤ (s/4)^2*(n+3:ℕ) := by linarith only [hm]
  have h := all_upper hs.le (by positivity) hk hv hl
  have he : stay s * (1+2*field s*(s/4)) = 1-(s/(1+s))^2/2 := by
    unfold stay field scale
    field_simp
    ring
  rwa [he] at h

end
end Theory.KitaevPauli.Ring.LightWalk
