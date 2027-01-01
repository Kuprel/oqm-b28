import ArmPairParity

/-! Two positive vectors on the shorter chain and their exact equations. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Theory.KitaevCut.ArmPair
open ArmDrop Matrix Filter Set Join KitaevLimit Splice Theory.KitaevCut.Localization
open scoped Topology Real
noncomputable section

variable {n : ℕ} {t a r s p x y K c b : ℝ} {u v : Cube n → ℝ}
variable {H R : ℝ}

structure Coupled (t s : ℝ) (u v : V n) : Prop where
  left_pos : ∀ z, 0 < u z
  right_pos : ∀ z, 0 < v z
  unit : u ⬝ᵥ u + v ⬝ᵥ v = 1
  left : arm t n *ᵥ u = (s+1+t) • v + parity n * v
  right : arm t n *ᵥ v = (s-1-t) • u + parity n * u

theorem sections (ht : 0 < t) {w : V (n+1)} (hw : Good (arm t (n+1)) w s) :
    Coupled t s (part false w) (part true w) := by
  have hw' := arm_positive ht hw
  refine ⟨fun i => hw' _,fun i => hw' _,(dot w w).symm.trans hw.unit,?_,?_⟩
  · funext z
    have h := part_arm t w true z
    rw [hw.eig,part_smul] at h
    simp only [sign,Bool.not_true,Pi.smul_apply,smul_eq_mul] at h
    simp only [Pi.smul_apply,Pi.add_apply,Pi.mul_apply,smul_eq_mul]
    linarith only [h]
  · funext z
    have h := part_arm t w false z
    rw [hw.eig,part_smul] at h
    simp only [sign,Bool.not_false,Pi.smul_apply,smul_eq_mul] at h
    simp only [Pi.smul_apply,Pi.add_apply,Pi.mul_apply,smul_eq_mul]
    linarith only [h]

theorem twice (h : Coupled t s u v) (i : Cube n) :
    ∃ r, (r = t ∨ r = 2+t) ∧
      (arm t n *ᵥ (arm t n *ᵥ u)) i =
        (s^2-(1+t-parity n i)^2)*u i + 2*r*v i ∧
      (arm t n *ᵥ (arm t n *ᵥ v)) i =
        (s^2-(1+t+parity n i)^2)*v i + 2*r*u i := by
  obtain ⟨r,hr,ha⟩ := anti t i
  refine ⟨r,hr,?_,?_⟩
  · rw [h.left,mulVec_add,mulVec_smul,Pi.add_apply,eq_sub_of_add_eq (ha v),h.right]
    simp only [Pi.add_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul]
    ring
  · rw [h.right,mulVec_add,mulVec_smul,Pi.add_apply,eq_sub_of_add_eq (ha u),h.left]
    simp only [Pi.add_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul]
    ring

theorem relations (h : Coupled t s u v) (i : Cube n) :
    (arm t n *ᵥ u) i = (s+1+t+parity n i)*v i ∧
    (arm t n *ᵥ v) i = (s-1-t+parity n i)*u i := by
  rw [h.left,h.right]
  simp only [Pi.add_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul,add_mul,and_self]

end
end Theory.KitaevCut.ArmPair
