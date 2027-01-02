import LightWalkMix

/-! Bounding a relative change using the estimate at twice the edge weight. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.LightWalk
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Duo FirstHit
open Untouched
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
variable {a b c d r s t z y w h p q : ℝ}

theorem mix_power (hh : 0 ≤ h) (hh' : h ≤ 1) (hx : 0 ≤ w) (k : ℕ) :
    1 ≤ ((1+h*w)^k)^(1-h) * (((1+h*w)/(1+w))^k)^h := by
  have hu := weighted_unit hh hh' (by norm_num : (0:ℝ) < 1)
    (by positivity : 0 < 1+w) (by positivity : 0 < 1+h*w) (by linarith)
  rw [div_one] at hu
  have hp : 0 ≤ 1+h*w := by positivity
  have hq : 0 ≤ (1+h*w)/(1+w) := by positivity
  rw [← Real.rpow_natCast_mul hp,← Real.rpow_natCast_mul hq,mul_comm (k:ℝ) (1-h),
    mul_comm (k:ℝ) h,Real.rpow_mul_natCast hp,Real.rpow_mul_natCast hq,← mul_pow]
  exact one_le_pow₀ hu

theorem relative (ha : 0 ≤ a) (ha' : a ≤ 1) (hab : a ≤ b) (hz : 0 < z) (hy : 0 ≤ y)
    (hh : 0 ≤ h) (hh' : h ≤ 1) (hgeom : 1 ≤ (y/z)^(1-h) * (2:ℝ)^h)
    (hr : 0 < r) (hk : k ≤ 2*m) (hm : (m:ℝ) ≤ r^2*(n+3:ℕ)) :
    evolve a z n k ∅ ≤ (1+h*(4*z*r))^k * evolve b y n k ∅ := by
  let w := 4*z*r
  let p := (1+h*w)^k
  let q := ((1+h*w)/(1+w))^k
  have hw : 0 ≤ w := by unfold w; positivity
  have hp : 0 ≤ p := by unfold p; positivity
  have hq : 0 ≤ q := by unfold q; positivity
  have h1 := mix ha hab hz hy hh hh' hgeom k (∅ : Mask n) hp hq (mix_power hh hh' hw k)
  have h2 := empty_upper ha ha' (show 0 ≤ 2*z by positivity) hr hk hm
  have h3 := empty_lower (ha.trans hab) hy n k
  have he : q * rate n (2*z) r ^ k = p * ((n+3:ℕ):ℝ)^k := by
    have he' : rate n (2*z) r = ((n+3:ℕ):ℝ)*(1+w) := by unfold rate w; ring
    rw [he']
    unfold p q
    rw [← mul_pow,← mul_pow]
    congr 1
    field_simp
  have hc : q * evolve a (2*z) n k ∅ ≤ p * evolve b y n k ∅ :=
    (mul_le_mul_of_nonneg_left h2 hq).trans (he.le.trans (mul_le_mul_of_nonneg_left h3 hp))
  change evolve a z n k ∅ ≤ p * evolve b y n k ∅
  linarith only [h1,mul_le_mul_of_nonneg_left hc hh]

end
end Theory.KitaevPauli.Ring.LightWalk
