import SpliceInterval
import CutDirection

/-! The square on a fixed ground vector at a nearby coupling. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Theory.KitaevCut.ArmDrop
open Matrix Filter Set Join KitaevLimit Splice Theory.KitaevCut.Localization
open scoped Topology Real
noncomputable section

variable {n : ℕ} {t a r s p x y K c b : ℝ} {u v : Cube n → ℝ}

def weight (n : ℕ) : ℝ := (n:ℝ) + 1

theorem weight_pos (n : ℕ) : 0 < weight n := by unfold weight; positivity

def slope (u : Cube n → ℝ) : ℝ := u ⬝ᵥ (direction n *ᵥ u)

theorem trial (hu : Good (arm t n) u s) (x : ℝ) :
    q (arm x n) u = s^2 + 2 * (x-t) * s * slope u + (x-t)^2 * weight n := by
  have h := direction_norm u
  rw [hu.unit,mul_one,q] at h
  have ha : arm x n = arm t n + (x-t) • direction n := by
    rw [arm,arm,affine x t]
    abel
  rw [q,ha,add_mulVec,hu.eig,smul_mulVec]
  simp only [dotProduct_add,add_dotProduct,dotProduct_smul,smul_dotProduct,smul_eq_mul,
    hu.unit,h,dotProduct_comm (direction n *ᵥ u) u]
  unfold slope weight
  ring

theorem at_point (hu : Good (arm t n) u s) : q (arm t n) u = s^2 := by
  simp [trial hu t]

theorem slope_sq (hu : u ⬝ᵥ u = 1) : (slope u)^2 ≤ weight n := by
  have hz := dot_self_nonneg ((direction n *ᵥ u) - slope u • u)
  have h := direction_norm u
  rw [hu,mul_one,q] at h
  simp only [dotProduct_sub,sub_dotProduct,dotProduct_smul,smul_dotProduct,smul_eq_mul,
    hu,h,dotProduct_comm (direction n *ᵥ u) u] at hz
  unfold slope at *
  unfold weight
  linarith

theorem trial_continuous (n : ℕ) :
    Continuous (fun z : ℝ × (Cube n → ℝ) => q (arm z.1 n) z.2) := by
  have ha : ∀ x, arm x n = arm 0 n + x • direction n := by
    intro x
    rw [arm,arm,affine x 0,sub_zero]; abel
  simp_rw [show ∀ x v, q (arm x n) v = q (arm 0 n + x • direction n) v from
    fun x v => congrArg (fun A => q A v) (ha x)]
  unfold q dotProduct mulVec dotProduct
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  fun_prop

end
end Theory.KitaevCut.ArmDrop
