import DriftLimit
import RelativeGround

/-!
# A signed ground vector as a trial for the one-pin problem
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Drift
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open Splice Descent
open scoped Real

variable {u v : Vec n}

theorem parity_pair (hu : u ⬝ᵥ u = 1) : |u ⬝ᵥ (L n *ᵥ u)| ≤ 1 := by
  have h := dot_self_nonneg (u - L n *ᵥ u)
  have h' := dot_self_nonneg (u + L n *ᵥ u)
  simp only [sub_dotProduct,dotProduct_sub,add_dotProduct,dotProduct_add,
    unit_image (L_symm n) (L_sq n) u,hu,dotProduct_comm (L n *ᵥ u) u] at h h'
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem upper_square (hu : Good (D t n) u s) :
    Theory.KitaevCut.q (arm t n) u ≤ (|s|+1)^2 := by
  have h := abs_le.mp ((abs_mul s (u ⬝ᵥ (L n *ᵥ u))).le.trans
    (mul_le_of_le_one_right (abs_nonneg _) (parity_pair hu.unit)))
  rw [Theory.KitaevCut.q,arm,add_mulVec,hu.eig]
  simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    unit_image (L_symm n) (L_sq n) u,hu.unit,dotProduct_comm (L n *ᵥ u) u]
  linarith only [h.2,sq_abs s]

theorem lower_square (hu : Good (D t n) u s) (hs : 0 ≤ s) :
    (s-1)^2 ≤ Theory.KitaevCut.q (arm t n) u := by
  rw [Theory.KitaevCut.q,arm,add_mulVec,hu.eig]
  simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    unit_image (L_symm n) (L_sq n) u,hu.unit,dotProduct_comm (L n *ᵥ u) u]
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp (parity_pair hu.unit)).1 hs]

theorem near_root (ht : 0 < t) (hu : Good (D t n) u s) (hv : Good (arm t n) v a) :
    |s| ≤ a+1 := by
  have h := hu.least v
  have he : D t n = arm t n - L n := by rw [arm,add_sub_cancel_right]
  rw [hv.unit,mul_one,Theory.KitaevCut.q,he,sub_mulVec,hv.eig] at h
  simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    unit_image (L_symm n) (L_sq n) v,hv.unit,dotProduct_comm (L n *ᵥ v) v] at h
  have hp := ht.trans_le (signed_lower ht hv)
  have hs : s^2 ≤ (a+1)^2 := by
    linarith only [h,mul_le_mul_of_nonneg_left (abs_le.mp (parity_pair hv.unit)).1 hp.le]
  exact abs_le_of_sq_le_sq hs (by positivity)

theorem near_cost (ht : 0 < t) (ht' : t ≤ 1) (hu : Good (D t n) u s)
    (hw : 8 ≤ r*√((n:ℝ)+1)) :
    Descent.cost t u ≤ Descent.level t n + r := by
  obtain ⟨v,a,hv⟩ := exists_arm ht n
  have h := near_root ht hu hv
  have hp := ht.trans_le (signed_lower ht hv)
  have ha := signed_bound ht ht' hv
  let w := √((n:ℝ)+1)
  have hw1 : 1 ≤ w := Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hw2 : w^2 = (n:ℝ)+1 := Real.sq_sqrt (by positivity)
  have he : (|s|+1)^2 ≤ (a+2)^2 := by gcongr ?_ ^ 2; linarith
  have hh : Theory.KitaevCut.q (arm t n) u ≤ a^2 + r*((n:ℝ)+1) := by
    rw [← hw2]
    change 8 ≤ r*w at hw
    linarith only [(upper_square hu).trans he,ha,hw1,
      mul_le_mul_of_nonneg_right hw (show 0 ≤ w by linarith)]
  rw [Descent.cost,Descent.level,← signed_signal ht hv]
  have hn : 0 < (n:ℝ)+1 := by positivity
  field_simp
  linarith only [hh]

end
end Theory.KitaevCut.Drift
