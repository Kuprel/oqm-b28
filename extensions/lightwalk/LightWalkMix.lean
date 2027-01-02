import LightWalkBridge

/-! Interpolating the marked edge weight before summing over paths. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.LightWalk
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Duo FirstHit
open Untouched
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
variable {a b c d r s t z y w h p q : ℝ}

theorem weighted_unit {x y : ℝ} (hh : 0 ≤ h) (hh' : h ≤ 1) (hx : 0 < x) (hy : 0 < y)
    (hp : 0 < p) (hxy : (1-h)*x + h*y ≤ p) :
    1 ≤ (p/x)^(1-h) * (p/y)^h := by
  have hg := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr hh') hh hx.le hy.le
    (show 1-h+h = 1 by ring)
  rw [Real.div_rpow hp.le hx.le,Real.div_rpow hp.le hy.le,div_mul_div_comm,← Real.rpow_add hp,
    show 1-h+h = 1 by ring,Real.rpow_one]
  exact (one_le_div (by positivity)).mpr (hg.trans hxy)

theorem geom_mul {x y : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hpq : 1 ≤ p^(1-h) * q^h) (hxy : 1 ≤ x^(1-h) * y^h) :
    1 ≤ (p*x)^(1-h) * (q*y)^h := by
  rw [Real.mul_rpow hp hx,Real.mul_rpow hq hy,mul_mul_mul_comm]
  exact one_le_mul_of_one_le_of_one_le hpq hxy

theorem mix (ha : 0 ≤ a) (hab : a ≤ b) (hz : 0 < z) (hy : 0 ≤ y)
    (hh : 0 ≤ h) (hh' : h ≤ 1) (hgeom : 1 ≤ (y/z)^(1-h) * (2:ℝ)^h)
    (k : ℕ) (S : Mask n) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : 1 ≤ p^(1-h) * q^h) :
    evolve a z n k S ≤
    (1-h)*p*evolve b y n k S + h*q*evolve a (2*z) n k S := by
  induction k generalizing S p q with
  | zero =>
    have hu := hpq.trans
      (Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr hh') hh hp hq (by ring))
    simp only [evolve]
    split <;> simp [hu]
  | succ k ih =>
    rw [evolve,evolve,evolve,stepMask,stepMask,stepMask,
      Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    have hw : weight a S v ≤ weight b S v := by
      unfold weight
      split <;> linarith
    have hm := mul_le_mul_of_nonneg_left (ih (motion v S) hp hq hpq) (weight_nonneg ha S v)
    have hc := mul_le_mul_of_nonneg_left hw (show
        0 ≤ (1-h)*p*evolve b y n k (motion v S) from
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hh') hp) (evolve_nonneg (ha.trans hab) hy _ _ _))
    have hd := mul_le_mul_of_nonneg_left (ih (swapBit S (v+1)) (mul_nonneg hp (div_nonneg hy hz.le))
      (mul_nonneg hq (by norm_num : (0:ℝ) ≤ 2))
      (geom_mul hp hq (div_nonneg hy hz.le) (by norm_num) hpq hgeom)) hz.le
    have he : z * ((1-h)*(p*(y/z))*evolve b y n k (swapBit S (v+1))) =
      (1-h)*p*(y*evolve b y n k (swapBit S (v+1))) := by field_simp
    rw [mul_add,he] at hd
    linarith only [hd,hc,hm]

end
end Theory.KitaevPauli.Ring.LightWalk
