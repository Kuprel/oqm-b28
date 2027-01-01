import KinkNextLayout

/-! Nonnegativity of the coordinates and scaling of the quadratic form. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Theory.KitaevCut.KinkNext
open Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization ReflectCut
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p : ℝ} {v w u : V n}
open KinkWindow

open KinkMatrix PackForm
variable {a₀ a₁ : ℤ}

theorem begin_nn {A B : Point 5 7 6} (ha : Begin a₀ A) (hb : Begin a₁ B)
    (he : s+t = 1) {x : V 5} (h : Window (s*param a₀+t*param a₁) x 0) :
    ∀ i, 0 ≤ atPoint s t A.test B.test x i := by
  have e : put (empty 5 5) x = (4000:ℝ) • (0 : V 5) := by rw [put_empty,smul_zero]
  apply node_nn ha.sign hb.sign (by decide) x e e he
  rw [put_ident,fixed_at he]
  exact h

theorem end_nn {A B : Point 5 7 6} (ha : Finish a₀ A) (hb : Finish a₁ B)
    (he : s+t = 1) {x y : V 5} (h : Window (s*param a₀+t*param a₁) x y)
    (hr : rem (s*param a₀+t*param a₁) x y = 0) :
    ∀ i, 0 ≤ atPoint s t A.test B.test x i := by
  apply node_nn ha.sign hb.sign (by decide) x (minus_apply a₀ x) (minus_apply a₁ x) he
  rw [put_ident,smul_neg,smul_neg,← neg_add,affine_action _ _ _ _ he]
  have e : -(D (s*param a₀+t*param a₁) 5 *ᵥ x) = y := by
    rw [rem,neg_eq_zero] at hr
    exact (eq_neg_of_add_eq_zero_right hr).symm
  rw [e]
  exact h

theorem inside_nn {A B : Point 7 8 6} (ha : Inside a₀ A) (hb : Inside a₁ B)
    (he : s+t = 1) {x y : V 6} (h : Window (s*param a₀+t*param a₁) x y) :
    ∀ i, 0 ≤ atPoint s t A.test B.test (both x y) i := by
  have e : put (scale 4000 (snd (ident 7))) (both x y) = (4000:ℝ) • y := by
    rw [put_scale,put_snd,put_ident,hi_both,Int.cast_ofNat]
  apply node_nn ha.sign hb.sign (by decide) (both x y) e e he
  rw [put_fst,put_ident,lo_both,fixed_at he]
  exact h

def Q (s t : ℝ) (X Y : ZM 6 6) : Form6 :=
  fun v w => value s t X Y (both v w) / 1000000000

theorem form_zero (X Y : ZM 6 6) (s t : ℝ) :
    value s t X Y 0 = 0 := by simp [value,bil]

theorem form_scale (a s t : ℝ) (X Y : ZM 6 6) (v w : V 5) :
    value s t X Y (a • both v w) = a^2 * 1000000000 * Q s t X Y v w := by
  simp only [value,Q,bil,put,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  ring

end
end Theory.KitaevCut.KinkNext
