import InsetJointInteger

/-!
# Extending the checks to the full parameter box

The local test is concave in epsilon and affine in each squared
radius. The coefficient of the first squared radius is nonnegative.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Inset.Joint
open Finset Separator Lengths
noncomputable section

theorem between {a b r L A B : ℝ} (hab : a < b) (hr : r ∈ Set.Icc a b)
    (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h : (b-r)*A + (r-a)*B ≤ (b-a)*L) : 0 ≤ L := by
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr hab)
  exact le_trans (add_nonneg (mul_nonneg (sub_nonneg.mpr hr.2) ha)
    (mul_nonneg (sub_nonneg.mpr hr.1) hb)) h

namespace Patch

variable {L : Patch} {e s t a b x u v w : ℝ}

theorem in_t (hab : a < b) (ht : t ∈ Set.Icc a b)
    (ha : 0 ≤ L.test e s a x u v w) (hb : 0 ≤ L.test e s b x u v w) :
    0 ≤ L.test e s t x u v w := by
  apply between hab ht ha hb
  unfold test change
  exact le_of_eq (by ring)

theorem in_e (hab : a < b) (he : e ∈ Set.Icc a b)
    (ha : 0 ≤ L.test a s t x u v w) (hb : 0 ≤ L.test b s t x u v w) :
    0 ≤ L.test e s t x u v w := by
  apply between hab he ha hb
  have h : 0 ≤ (b-a)*(b-e)*(e-a)*(2000+3*(L.size:ℝ))*(u-v)^2 := by
    have := sub_pos.mpr hab
    have := sub_nonneg.mpr he.2
    have := sub_nonneg.mpr he.1
    positivity
  unfold test
  linarith only [h]

theorem in_s (h : 0 ≤ L.last.a) (hs : a ≤ s)
    (ha : 0 ≤ L.test e a t x u v w) :
    0 ≤ L.test e s t x u v w := by
  have hv : 0 ≤ val L.last.a := div_nonneg (by exact_mod_cast h) p_pos.le
  have hl : 0 ≤ 2000*(L.size:ℝ)*(s-a)*val L.last.a*u^2 := by
    have := sub_nonneg.mpr hs
    positivity
  unfold test change at ha ⊢
  linarith only [ha,hl]

def good (L : Patch) :=
  decide (0 ≤ L.last.a) &&
  (L.block lowE lowSq).good && (L.block lowE highSq).good &&
  (L.block highE lowSq).good && (L.block highE highSq).good

theorem on_box (h : L.good = true) (he : e ∈ Set.Icc (0.08:ℝ) 0.13)
    (hs : s ∈ Radius) (ht : t ∈ Radius) (x u v w : ℝ) :
    0 ≤ L.test e (s^2) (t^2) x u v w := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at h
  apply in_s h.1.1.1.1 (circle hs).1
  apply in_e (by norm_num [val,lowE,highE,P]) (parameter he) <;>
    apply in_t (by norm_num [val,lowSq,highSq,P]) (circle ht)
  · exact integer h.1.1.1.2 _ _ _ _
  · exact integer h.1.1.2 _ _ _ _
  · exact integer h.1.2 _ _ _ _
  · exact integer h.2 _ _ _ _

end Patch

end
end Theory.KitaevCut.Inset.Joint
