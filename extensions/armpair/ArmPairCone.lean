import ArmPairCouple

/-! A lower bound for the square holds in every coordinate of both sections. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Theory.KitaevCut.ArmPair
open ArmDrop Matrix Filter Set Join KitaevLimit Splice Theory.KitaevCut.Localization
open scoped Topology Real
noncomputable section

variable {n : ℕ} {t a r s p x y K c b : ℝ} {u v : Cube n → ℝ}
variable {H R : ℝ}

def cone (t k : ℝ) (u : V n) : Prop :=
  (∀ i, 0 < u i) ∧ (∀ i, 0 ≤ (arm t n *ᵥ u) i) ∧
  (∀ i, k*u i < (arm t n *ᵥ (arm t n *ᵥ u)) i)

theorem square_rows (ht : 0 < t) (h : Coupled t s u v) (i : Cube n) :
    (s^2-(2+t)^2)*u i < (arm t n *ᵥ (arm t n *ᵥ u)) i ∧
    (s^2-(2+t)^2)*v i < (arm t n *ᵥ (arm t n *ᵥ v)) i := by
  obtain ⟨r,hr,hu,hv⟩ := twice h i
  have hr' : 0 < r := by rcases hr with rfl|rfl <;> linarith
  have aux (z : ℝ) (hz : z = 1 ∨ z = -1) : (1+t-z)^2 ≤ (2+t)^2 := by
    rcases hz with rfl|rfl <;> nlinarith
  have hu' := mul_le_mul_of_nonneg_right
    (sub_le_sub_left (aux _ (signs i)) (s^2)) (h.left_pos i).le
  have hv' := mul_le_mul_of_nonneg_right
    (sub_le_sub_left (aux (-parity n i) (by rcases signs i with h|h <;> simp [h])) (s^2))
    (h.right_pos i).le
  rw [sub_neg_eq_add] at hv'
  rw [hu,hv]
  exact ⟨lt_add_of_le_of_pos hu' (mul_pos (by positivity) (h.right_pos i)),
    lt_add_of_le_of_pos hv' (mul_pos (by positivity) (h.left_pos i))⟩

theorem cones (ht : 0 < t) (hs : 2+t ≤ s) (h : Coupled t s u v)
    (hk : K ≤ s^2-(2+t)^2) : cone t K u ∧ cone t K v := by
  refine ⟨⟨h.left_pos,?_,?_⟩,⟨h.right_pos,?_,?_⟩⟩
  · intro i
    rw [(relations h i).1]
    exact mul_nonneg (by rcases signs i with a|a <;> linarith) (h.right_pos i).le
  · intro i
    exact (mul_le_mul_of_nonneg_right hk (h.left_pos i).le).trans_lt (square_rows ht h i).1
  · intro i
    rw [(relations h i).2]
    exact mul_nonneg (by rcases signs i with a|a <;> linarith) (h.left_pos i).le
  · intro i
    exact (mul_le_mul_of_nonneg_right hk (h.right_pos i).le).trans_lt (square_rows ht h i).2

theorem strictly_inside (ht : 0 < t) (hs : 2+t < s) (h : Coupled t s u v)
    (i : Cube n) : 0 < (arm t n *ᵥ u) i ∧ 0 < (arm t n *ᵥ v) i := by
  rw [(relations h i).1,(relations h i).2]
  exact ⟨mul_pos (by rcases signs i with a|a <;> linarith) (h.right_pos i),
    mul_pos (by rcases signs i with a|a <;> linarith) (h.left_pos i)⟩

theorem at_edge (h : Coupled t (2+t) u v) (i : Cube n) (hi : parity n i = -1) :
    (arm t n *ᵥ v) i = 0 := by
  rw [(relations h i).2,hi]
  ring

end
end Theory.KitaevCut.ArmPair
