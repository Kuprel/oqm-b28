import KinkMatrixLayout

/-!
# Transfer window nonnegativity to the matrix certificate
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

theorem nn_both (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, 0 ≤ w i)
    (i : Cube (n+1)) : 0 ≤ both v w i := by
  cases i with
  | inl j => exact hv j
  | inr j => exact hw j

theorem visible_nn (ha : 0 ≤ a) (hw : Window t v w) (i : Cube (n+2)) :
    0 ≤ visible a t v w i :=
  nn_both (nn_both (fun i => (hw.pos i).le) hw.left)
    (nn_both (fun j => mul_nonneg ha (hw.dual j))
      (fun j => mul_nonneg ha (hw.right j))) i

theorem visible_join (a s t p q : ℝ) (he : s+t = 1) (x y z : V n) :
    s • visible a p x y + t • visible a q x z =
    visible a (s*p+t*q) x (s • y + t • z) := by
  have h (v : V n) : s • v + t • v = v := by rw [← add_smul,he,one_smul]
  rw [visible,visible,visible,both_linear,both_linear,both_linear,h,h]
  congr 2
  rw [rem,rem,rem,← affine_action s t p q he x]
  have r : -(s • (D p n *ᵥ x) + t • (D q n *ᵥ x) + (s • y+t • z)) =
      s • -(D p n *ᵥ x + y) + t • -(D q n *ᵥ x + z) := by module
  rw [r,wadd,wscale,wscale]
  module

theorem node_nn {A B : ZM (n+2) m} {p q r : ℤ} {X Y Z : ZM n m}
    (hp : Signs A p r X Y) (hq : Signs B q r X Z) (hr : 0 < r) (x : V m)
    {y z : V n} (hy : put Y x = (4000:ℝ) • y) (hz : put Z x = (4000:ℝ) • z)
    (he : s+t = 1) (hw : Window (s*((p:ℝ)/1000)+t*((q:ℝ)/1000)) (put X x)
      (s • y + t • z)) (i : Cube (n+2)) : 0 ≤ atPoint s t A B x i := by
  rw [atPoint,signs_at hp hr x hy,signs_at hq hr x hz,
    smul_comm s,smul_comm t,← smul_add,visible_join _ _ _ _ _ he,Pi.smul_apply,smul_eq_mul]
  have hf : 0 < f := f_pos
  exact mul_nonneg (by norm_num) (visible_nn (by positivity) hw _)

end
end Theory.KitaevCut.KinkMatrix
