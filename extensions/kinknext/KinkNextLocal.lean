import KinkNextSignals

/-! How the segment test implies the window inequalities. -/

set_option autoImplicit false
set_option maxHeartbeats 9200000
set_option maxRecDepth 1500
namespace Theory.KitaevCut.KinkNext
open Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization ReflectCut
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p : ℝ} {v w u : V n}
open KinkWindow

open KinkMatrix PackForm
attribute [local irreducible] PackForm.Good KinkMatrix.nn KinkMatrix.every KinkMatrix.atPoint KinkMatrix.bil
variable {a₀ a₁ : ℤ}

def LeftWeight (T : ZM 5 5) : Prop := ∀ x : V 5, bil x T x = 0
def RightWeight (T : ZM 5 5) : Prop := ∀ x : V 5, bil x T x = 8 * short x
def MainWeight (T : ZM 7 7) : Prop := ∀ x y : V 6, bil (both x y) T (both x y) = 8 * cost 5 (hi x)

variable (hs : 0 ≤ s) (ht : 0 ≤ t) (he : s+t = 1)
include hs ht he

theorem left_check {A B : Point 5 7 6} {T : ZM 5 5}
    (ha : Begin a₀ A) (hb : Begin a₁ B) (hc : PackForm.Good 8 T A B) (hw : LeftWeight T)
    (x : V 5) (h : Window (s*param a₀+t*param a₁) x 0) : Q s t A.form B.form x 0 ≤ 0 := by
  have p := PackForm.conclude (T := T) (A := A) (B := B) (s := s) (t := t) hc hs ht he x ⟨_,h.pos (vac 5)⟩ (begin_nn ha hb he h)
  rw [goalForm,(begin_at ha hb he x).1,(begin_at ha hb he x).2,hw,form_zero,form_scale] at p
  linarith only [p]

theorem right_check {A B : Point 5 7 6} {T : ZM 5 5}
    (ha : Finish a₀ A) (hb : Finish a₁ B) (hc : PackForm.Good 8 T A B) (hw : RightWeight T)
    (x y : V 5) (h : Window (s*param a₀+t*param a₁) x y)
    (hr : rem (s*param a₀+t*param a₁) x y = 0) : 0 < short x + Q s t A.form B.form x y := by
  have p := PackForm.conclude (T := T) (A := A) (B := B) (s := s) (t := t) hc hs ht he x ⟨_,h.pos (vac 5)⟩ (end_nn ha hb he h hr)
  have e : -(D (s*param a₀+t*param a₁) 5 *ᵥ x) = y := by
    rw [rem,neg_eq_zero] at hr
    exact (eq_neg_of_add_eq_zero_right hr).symm
  rw [goalForm,(end_at ha hb he x).1,(end_at ha hb he x).2,e,hw,form_zero,form_scale] at p
  norm_num only [PackForm.factor,PackForm.denom,KinkMatrix.unit,Int.cast_mul,Int.cast_ofNat] at p
  linarith only [p]

theorem main_check {A B : Point 7 8 6} {T : ZM 7 7}
    (ha : Inside a₀ A) (hb : Inside a₁ B) (hc : PackForm.Good 4 T A B) (hw : MainWeight T)
    (x y : V 6) (h : Window (s*param a₀+t*param a₁) x y) :
    Q s t A.form B.form (lo x) (KinkWindow.pass (s*param a₀+t*param a₁) x y) ≤
      cost 5 (hi x) + 2 * Q s t A.form B.form (avg 5 x) (avg 5 y) := by
  have hx : ∃ i, 0 < both x y i := ⟨Sum.inl (vac 6),h.pos _⟩
  have p := PackForm.conclude (T := T) (A := A) (B := B) (s := s) (t := t) hc hs ht he (both x y) hx (inside_nn ha hb he h)
  rw [goalForm,(inside_at ha hb he x y).1,(inside_at ha hb he x y).2,hw,form_scale,form_scale] at p
  norm_num only [PackForm.factor,PackForm.denom,KinkMatrix.unit,Int.cast_mul,Int.cast_ofNat] at p
  linarith only [p]

end
end Theory.KitaevCut.KinkNext
