import ReboundRates

/-! A common part of the return distribution and a geometric probability law. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.Rebound
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Duo FirstHit
open Untouched
open LightWalk Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
variable {a b c d r s t z y w h p q α β : ℝ}

def low (s : ℝ) (n : ℕ) := stay s - 1/factor s n
def lossRate (s : ℝ) := (s/(1+s))^2
def minor (s : ℝ) (n k : ℕ) := lossRate s * low s n ^ k
def geom (s : ℝ) (k : ℕ) := lossRate s * stay s ^ k
def error (s : ℝ) (n : ℕ) : ℝ := 1/(1+((n+3:ℕ):ℝ)*s^2)

theorem low_eq (hs : 0 ≤ s) (n : ℕ) :
    low s n = (((n+2:ℕ):ℝ) + ((n+3:ℕ):ℝ)*(s+s)) / factor s n := by
  unfold low stay LightWalk.scale factor
  field_simp
  push_cast
  ring

theorem low_nonneg (hs : 0 ≤ s) (n : ℕ) : 0 ≤ low s n := by
  rw [low_eq hs]
  exact div_nonneg (by positivity) (factor_pos hs n).le

theorem low_lt (hs : 0 ≤ s) (n : ℕ) : low s n < stay s :=
  sub_lt_self _ (one_div_pos.mpr (factor_pos hs n))

theorem minor_le_drop (hs : 0 ≤ s) (n k : ℕ) : minor s n k ≤ dropAt s n k := by
  rw [minor,lossRate,low_eq hs,drop_formula hs]
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (back_floor hs n k) (sq_nonneg s)) (pow_nonneg (factor_pos hs n).le _))
  rw [div_pow,div_pow,pow_succ' (factor s n) k]
  unfold factor
  field_simp
  exact le_refl _

theorem minor_le_geom (hs : 0 ≤ s) (n k : ℕ) : minor s n k ≤ geom s k :=
  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (low_nonneg hs n) (low_lt hs n).le k) (sq_nonneg _)

theorem geom_sum (hs : 0 < s) : HasSum (geom s) 1 := by
  have hl : stay s < 1 := by simpa [stay,LightWalk.scale] using stay_lt (by norm_num : (0:ℝ) ≤ 0) hs
  have he : lossRate s * (1-stay s)⁻¹ = 1 := by
    rw [← div_eq_mul_inv,div_eq_iff (sub_ne_zero.mpr hl.ne')]
    unfold lossRate stay LightWalk.scale
    field_simp
    ring
  have h := (hasSum_geometric_of_lt_one (stay_pos hs.le).le hl).mul_left (lossRate s)
  rw [he] at h
  exact h

theorem minor_sum (hs : 0 < s) (n : ℕ) : HasSum (minor s n) (1-error s n) := by
  have hl := (low_lt hs.le n).trans_le (stay_le hs.le)
  have he : lossRate s * (1-low s n)⁻¹ = 1-error s n := by
    rw [← div_eq_mul_inv,div_eq_iff (sub_ne_zero.mpr hl.ne')]
    unfold lossRate low stay LightWalk.scale factor error
    field_simp
    ring
  have h := (hasSum_geometric_of_lt_one (low_nonneg hs.le n) hl).mul_left (lossRate s)
  rw [he] at h
  exact h

end
end Theory.KitaevPauli.Ring.Rebound
