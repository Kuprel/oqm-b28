import ShadeReserve

/-!
# A bilinear comparison for replacing one marked step
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Shade
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

variable {x y : Vec n}

theorem weighted (hx : Cone x) (hy : Cone y) :
    2 * (x ⬝ᵥ (paint n *ᵥ y)) + x ⬝ᵥ (reserve n *ᵥ y) ≤
      3 * (x ⬝ᵥ (plain n *ᵥ y)) := by
  have he : ∑ i, x i * ((2 * (paint n *ᵥ y) i) + (reserve n *ᵥ y) i) ≤
      ∑ i, x i * (3 * (plain n *ᵥ y) i) := by
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hx.1 i)
    simp only [mulVec,dotProduct,Finset.mul_sum,← Finset.sum_add_distrib]
    apply sum_le_sum
    intro j _
    simpa only [add_mul,mul_assoc] using mul_le_mul_of_nonneg_right (entry i j) (hy.1 j)
  simpa only [dotProduct,Finset.mul_sum,Finset.sum_add_distrib,mul_add,
    mul_left_comm (x _) (2:ℝ),mul_left_comm (x _) (3:ℝ)] using he

theorem saving (hx : Cone x) (hy : Cone y) :
    2 * (x ⬝ᵥ (paint n *ᵥ y)) + 3 * (x ⬝ᵥ y) + 4 * (x ⬝ᵥ y - x ⬝ᵥ (J n *ᵥ y)) ≤
      3 * (x ⬝ᵥ (idle n *ᵥ y)) := by
  have he := weighted hx hy
  have h := hx.2.dot hy.2.retain
  rw [reserve,add_mulVec,smul_mulVec,sub_mulVec,one_mulVec,dotProduct_add,dotProduct_smul,
    smul_eq_mul,dotProduct_sub] at he
  unfold idle
  rw [real_natural,add_mulVec,one_mulVec,dotProduct_add]
  unfold plain at he
  linarith only [he,h]

theorem step_bound (hx : Cone x) (hy : Cone y) :
    2 * (x ⬝ᵥ (paint n *ᵥ y)) ≤ 3 * (x ⬝ᵥ (idle n *ᵥ y)) := by
  linarith only [saving hx hy,hx.2.dot hy.2,hx.2.compare hy.2]

end
end Theory.KitaevCut.Shade
