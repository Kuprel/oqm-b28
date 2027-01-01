import KinkMatrixSignals

/-!
# Translate positivity into the hypotheses of the four-bit theorem
-/

set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Theory.KitaevCut.KinkMatrix
open Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization ReflectCut
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p : ℝ} {v w u : V n}
variable {k l d : ℕ} {b c : ℤ}
open KinkWindow
variable {a₀ a₁ : ℤ} {X Y : ZM 4 4}

def LeftWeight (T : ZM 3 3) : Prop := ∀ x : V 3, bil x T x = 0
def RightWeight (T : ZM 3 3) : Prop := ∀ x : V 3, bil x T x = 8 * near x
def MainWeight (T : ZM 5 5) : Prop := ∀ x y : V 4, bil (both x y) T (both x y) = 8 * fee (hi x)

variable (hs : 0 ≤ s) (ht : 0 ≤ t) (he : s+t = 1)
include hs ht he

theorem left_check {A B : Node 3 5} {T : ZM 3 3}
    (ha : Begin a₀ A) (hb : Begin a₁ B) (hc : Valid 8 T A B) (hw : LeftWeight T)
    (x : V 3) (h : Window (s*param a₀+t*param a₁) x 0) : Q s t A.form B.form x 0 ≤ 0 := by
  have p := benefit hc hs ht he x ⟨_,h.pos (vac 3)⟩ (begin_nn ha hb he h)
  rw [target,(begin_at ha hb he x).1,(begin_at ha hb he x).2,hw,form_zero,form_scale] at p
  linarith only [p]

theorem right_check {A B : Node 3 5} {T : ZM 3 3}
    (ha : Finish a₀ A) (hb : Finish a₁ B) (hc : Valid 8 T A B) (hw : RightWeight T)
    (x y : V 3) (h : Window (s*param a₀+t*param a₁) x y)
    (hr : rem (s*param a₀+t*param a₁) x y = 0) : 0 < near x + Q s t A.form B.form x y := by
  have p := benefit hc hs ht he x ⟨_,h.pos (vac 3)⟩ (end_nn ha hb he h hr)
  have e : -(D (s*param a₀+t*param a₁) 3 *ᵥ x) = y := by
    rw [rem,neg_eq_zero] at hr
    exact (eq_neg_of_add_eq_zero_right hr).symm
  rw [target,(end_at ha hb he x).1,(end_at ha hb he x).2,e,hw,form_zero,form_scale] at p
  norm_num only [KinkMatrix.weight,den,unit,Int.cast_mul,Int.cast_ofNat] at p
  linarith only [p]

theorem main_check {A B : Node 5 6} {T : ZM 5 5}
    (ha : Inside a₀ A) (hb : Inside a₁ B) (hc : Valid 4 T A B) (hw : MainWeight T)
    (x y : V 4) (h : Window (s*param a₀+t*param a₁) x y) :
    Q s t A.form B.form (lo x) (KinkWindow.pass (s*param a₀+t*param a₁) x y) ≤
      fee (hi x) + 2 * Q s t A.form B.form (avg 3 x) (avg 3 y) := by
  have hx : ∃ i, 0 < both x y i := ⟨Sum.inl (vac 4),h.pos _⟩
  have p := benefit hc hs ht he (both x y) hx (inside_nn ha hb he h)
  rw [target,(inside_at ha hb he x y).1,(inside_at ha hb he x y).2,hw,form_scale,form_scale] at p
  norm_num only [KinkMatrix.weight,den,unit,Int.cast_mul,Int.cast_ofNat] at p
  linarith only [p]

end
end Theory.KitaevCut.KinkMatrix
