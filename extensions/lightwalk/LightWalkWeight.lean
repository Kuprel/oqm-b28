import LightWalkGain
import LightWalkDual

/-! An explicit interpolation parameter for any two weights. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.LightWalk
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Duo FirstHit
open Untouched
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
variable {a b c d r s t z y w h p q : ℝ}

def part (s t : ℝ) := 2*(s-t)/(2*s-t+2*s*t)

theorem part_denom (ht : 0 ≤ t) (hst : t < s) : 0 < 2*s-t+2*s*t := by
  have hs := ht.trans hst.le
  linarith only [ht,hst,mul_nonneg hs ht]

theorem part_nonneg (ht : 0 ≤ t) (hst : t < s) : 0 ≤ part s t :=
  div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hst.le)) (part_denom ht hst).le

theorem part_le (ht : 0 ≤ t) (hst : t < s) : part s t ≤ 1 := by
  rw [part,div_le_iff₀ (part_denom ht hst)]
  linarith only [ht,mul_nonneg (ht.trans hst.le) ht]

theorem part_geom (ht : 0 ≤ t) (hst : t < s) :
    1 ≤ (field t/field s)^(1-part s t) * (2:ℝ)^part s t := by
  have hs := ht.trans_lt hst
  rcases ht.eq_or_lt with h|h
  · subst t
    have he : part s 0 = 1 := by unfold part; field_simp; ring
    rw [he,sub_self,Real.rpow_zero,Real.rpow_one]
    norm_num
  have hf : 0 < field s := div_pos hs (scale_pos hs.le)
  have hg : 0 < field t := div_pos h (scale_pos ht)
  have hu : (1-part s t)*(field s/field t)+part s t*(1/2) ≤ 1 := by
    refine le_of_eq ?_
    have hd := part_denom ht hst
    unfold part field scale
    field_simp
    ring
  have hp := weighted_unit (part_nonneg ht hst) (part_le ht hst)
    (div_pos hf hg) (by norm_num : (0:ℝ)<1/2) one_pos hu
  simpa only [one_div,inv_div,inv_inv] using hp

theorem relative_field (ht : 0 ≤ t) (hst : t < s) (hr : 0 < r)
    (hk : k ≤ 2*m) (hm : (m:ℝ) ≤ r^2*(n+3:ℕ)) :
    evolve (slow s) (field s) n k ∅ ≤
    (1+part s t*(4*field s*r))^k * evolve (slow t) (field t) n k ∅ := by
  have hs := ht.trans_lt hst
  have hd : slow s ≤ slow t := one_div_le_one_div_of_le (scale_pos ht) (by unfold scale; linarith)
  exact relative (slow_pos hs.le).le (slow_le hs.le) hd (div_pos hs (scale_pos hs.le))
    (field_nonneg ht) (part_nonneg ht hst) (part_le ht hst) (part_geom ht hst) hr hk hm

end
end Theory.KitaevPauli.Ring.LightWalk
