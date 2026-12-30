import PropagationCharge

/-!
# Removing the interaction at the first bit of the square

A nonnegative matrix removes the first interaction. Its off-diagonal
blocks contain the first adjacent flip.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Propagation
open Filter Matrix Join Set KitaevLimit _root_.Theory.KitaevCut.Localization Splice Descent Boundary
open scoped Topology Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

def layer (t r : ℝ) (n : ℕ) : Mat (n+1) := fromBlocks
  ((4*(1+t)) • (1 : Mat n)) ((2*r) • T n) ((2*r) • T n) ((4:ℝ) • J n)

theorem peel (ht : 0 < t) (r : ℝ) (hn : 0 < n) :
    charge t r (n+1) * charge t r (n+1) + layer t r n =
      dup (charge t t n * charge t t n) +
        (r^2+4*(1+t)) • (1 : Mat (n+1)) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h := P_sq (endpoint ht m) (r/t)
  rw [div_mul_cancel₀ _ ht.ne'] at h
  rw [charge,insertSite,homogeneous ht,← dup_one,← dup_scale,← dup_add,dup,layer]
  erw [h,fromBlocks_add]
  congr 1
  all_goals module

theorem one_pos (n : ℕ) (i j : Cube n) : 0 ≤ (1 : Mat n) i j := by
  rw [Matrix.one_apply]; split <;> norm_num

theorem layer_le (ht : 0 < t) (hrt : r ≤ t) (n : ℕ)
    (x y : Cube (n+1)) :
    layer t r n x y ≤ (4*(1+t)) *
      ((1 : Mat (n+1)) x y + edge (n+1) 0 x y + edge (n+1) 1 x y) := by
  rw [edge_first,edge_step]
  have hJ (a b : Cube n) : J n a b ≤ (1 : Mat n) a b + edge n 0 a b := by
    cases n with
    | zero => rw [J];exact le_add_of_nonneg_right (edge_nonneg _ _ a b)
    | succ n => rw [edge_first];exact le_add_of_nonneg_left (one_pos _ _ _)
  have hj := (site ht n).jpos
  have hx := (site ht n).tpos
  rw [← dup_one]
  rcases x with x|x <;> rcases y with y|y <;>
    simp only [layer,dup,J,fromBlocks_apply₁₁,fromBlocks_apply₁₂,
      fromBlocks_apply₂₁,fromBlocks_apply₂₂,Matrix.zero_apply,Matrix.smul_apply,
      smul_eq_mul,add_zero,zero_add]
  · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (edge_nonneg _ _ _ _))
      (by positivity)
  · exact mul_le_mul_of_nonneg_right (by linarith) (hx x y)
  · exact mul_le_mul_of_nonneg_right (by linarith) (hx x y)
  · exact (mul_le_mul_of_nonneg_right (by linarith : 4 ≤ 4*(1+t)) (hj x y)).trans
      (mul_le_mul_of_nonneg_left (hJ x y) (by positivity))

theorem layer_ge (ht : 0 < t) (r : ℝ) (n : ℕ) (x y : Cube (n+1)) :
    (2*r) * edge (n+1) 0 x y ≤ layer t r n x y := by
  rw [edge_first]
  have hj := (site ht n).jpos
  rcases x with x|x <;> rcases y with y|y
  · change 2*r*0 ≤ 4*(1+t) * (1 : Mat n) x y
    rw [mul_zero];exact mul_nonneg (by positivity) (one_pos _ _ _)
  · exact le_rfl
  · exact le_rfl
  · change 2*r*0 ≤ 4 * J n x y
    rw [mul_zero];exact mul_nonneg (by norm_num) (hj _ _)

end
end Theory.KitaevCut.Propagation
