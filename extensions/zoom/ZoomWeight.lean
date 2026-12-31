import ZoomBand

/-!
# An exponential tilt controls the cost of discarding a tail
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Zoom
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open Real

def toll (L i : ℕ) (a h t x : ℝ) := (exp (-a*h))^L * (x * (t * exp h)^i)

theorem toll_nonneg {x : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ toll k i a h t x := by
  unfold toll
  positivity

theorem covered {x : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (h₀ : 0 ≤ ((i:ℝ)-a*k)*h) :
    x*t^i ≤ toll k i a h t x := by
  have he : 1 ≤ exp (-a*h)^k * exp h^i := by
    rw [← Real.exp_natCast_mul,← Real.exp_natCast_mul,← Real.exp_add,Real.one_le_exp_iff]
    linarith only [h₀]
  unfold toll
  rw [mul_pow]
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ x * t^i by positivity)]

variable {x y A B u v : ℝ}

theorem steer (ht : 0 < t) (hr : t < r)
    (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hleft : i < m → 0 < s → s*t^i ≤ A)
    (hright : m ≤ i → s < 0 → -s*r^i ≤ B) :
    r^m * (s*t^i - A) ≤ t^m * (s*r^i + B) := by
  have h₁ : 0 ≤ r^m := (pow_pos (ht.trans hr) m).le
  have h₂ : 0 ≤ t^m := (pow_pos ht m).le
  have key : r^m * (s*t^i) ≤ t^m * (s*r^i) →
      r^m * (s*t^i - A) ≤ t^m * (s*r^i + B) := by
    intro h
    linarith only [h,mul_nonneg h₁ ha,mul_nonneg h₂ hb]
  rcases lt_or_ge i m with hi|hi
  · rcases le_or_gt s 0 with hs|hs
    · apply key
      linarith only [mul_le_mul_of_nonpos_left (pair_order ht hr hi.le) hs]
    exact (mul_nonpos_of_nonneg_of_nonpos h₁ (sub_nonpos.mpr (hleft hi hs))).trans
      (mul_nonneg h₂ (add_nonneg (mul_nonneg hs.le (pow_pos (ht.trans hr) i).le) hb))
  rcases le_or_gt 0 s with hs|hs
  · apply key
    linarith only [mul_le_mul_of_nonneg_left (pair_order ht hr hi) hs]
  have hg : 0 ≤ s*r^i+B := by linarith only [hright hi hs]
  exact le_trans (mul_nonpos_of_nonneg_of_nonpos h₁
    (sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg hs.le (pow_pos ht i).le).trans ha)))
    (mul_nonneg h₂ hg)

theorem monomial (ht : 0 < t) (hr : t < r) (hu : u < 0) (hv : 0 < v)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (he : s = x-y)
    (hl : i < m → a*k ≤ (i:ℝ) → s ≤ 0)
    (hg : m ≤ i → (i:ℝ) ≤ b*k → 0 ≤ s) :
    r^m * (s*t^i - toll k i a u t x) ≤ t^m * (s*r^i + toll k i b v r y) := by
  refine steer ht hr (toll_nonneg hx ht.le) (toll_nonneg hy (ht.trans hr).le) ?_ ?_
  · intro hi hs
    have hw : (i:ℝ) < a*k := lt_of_not_ge fun hh => hs.not_ge (hl hi hh)
    exact (mul_le_mul_of_nonneg_right (show s ≤ x by linarith) (pow_pos ht i).le).trans
      (covered hx ht.le (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hw.le) hu.le))
  intro hi hs
  have hw : b*k < (i:ℝ) := lt_of_not_ge fun hh => hs.not_ge (hg hi hh)
  exact (mul_le_mul_of_nonneg_right (show -s ≤ y by linarith) (pow_pos (ht.trans hr) i).le).trans
    (covered hy (ht.trans hr).le (mul_nonneg (sub_nonneg.mpr hw.le) hv.le))

end
end Theory.KitaevCut.Zoom
