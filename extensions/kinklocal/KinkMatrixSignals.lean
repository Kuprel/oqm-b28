import KinkMatrixLayout4

/-!
# Verify that the test coordinates are nonnegative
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

theorem begin_nn {A B : Node 3 5} (ha : Begin a₀ A) (hb : Begin a₁ B)
    (he : s+t = 1) {x : V 3} (h : Window (s*param a₀+t*param a₁) x 0) :
    ∀ i, 0 ≤ atPoint s t A.test B.test x i := by
  have e : put (empty 3 3) x = (4000:ℝ) • (0 : V 3) := by rw [put_empty,smul_zero]
  apply node_nn ha.sign hb.sign (by decide) x e e he
  rw [put_ident,fixed_at he]
  exact h

theorem end_nn {A B : Node 3 5} (ha : Finish a₀ A) (hb : Finish a₁ B)
    (he : s+t = 1) {x y : V 3} (h : Window (s*param a₀+t*param a₁) x y)
    (hr : rem (s*param a₀+t*param a₁) x y = 0) :
    ∀ i, 0 ≤ atPoint s t A.test B.test x i := by
  apply node_nn ha.sign hb.sign (by decide) x (minus_apply a₀ x) (minus_apply a₁ x) he
  rw [put_ident,smul_neg,smul_neg,← neg_add,affine_action _ _ _ _ he]
  have e : -(D (s*param a₀+t*param a₁) 3 *ᵥ x) = y := by
    rw [rem,neg_eq_zero] at hr
    exact (eq_neg_of_add_eq_zero_right hr).symm
  rw [e]
  exact h

theorem inside_nn {A B : Node 5 6} (ha : Inside a₀ A) (hb : Inside a₁ B)
    (he : s+t = 1) {x y : V 4} (h : Window (s*param a₀+t*param a₁) x y) :
    ∀ i, 0 ≤ atPoint s t A.test B.test (both x y) i := by
  have e : put (scale 4000 (snd (ident 5))) (both x y) = (4000:ℝ) • y := by
    rw [put_scale,put_snd,put_ident,hi_both,Int.cast_ofNat]
  apply node_nn ha.sign hb.sign (by decide) (both x y) e e he
  rw [put_fst,put_ident,lo_both,fixed_at he]
  exact h

def Q (s t : ℝ) (X Y : ZM 4 4) : Form :=
  fun v w => value s t X Y (both v w) / 10000000

theorem form_zero (X Y : ZM 4 4) (s t : ℝ) :
    value s t X Y 0 = 0 := by simp [value,bil]

theorem form_scale (a s t : ℝ) (X Y : ZM 4 4) (v w : V 3) :
    value s t X Y (a • both v w) = a^2 * 10000000 * Q s t X Y v w := by
  simp only [value,Q,bil,put,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  ring

end
end Theory.KitaevCut.KinkMatrix
