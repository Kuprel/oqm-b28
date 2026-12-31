import HingeReturn

/-!
# A one-sided decomposition of the charge direction
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Arrow
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

/-- Alternating removal of a set bit, with a diagonal correction on odd weights. -/
noncomputable def remove : (n : ℕ) → Mat n :=
  Nat.rec (motive := fun n => Mat n) 0
    (fun n U => (fromBlocks U 0 1 (-1-U) : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ))

theorem remove_zero : remove 0 = 0 := rfl

theorem remove_succ (n : ℕ) :
    remove (n+1) = (fromBlocks (remove n) 0 1 (-1-remove n) :
      Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ) := rfl

theorem remove_square (n : ℕ) :
    remove n * remove n = -remove n := by
  induction n with
  | zero => simp [remove_zero]
  | succ n ih =>
    have hb (U : Mat n) (hU : U * U = -U) :
        let V := (fromBlocks U 0 1 (-1-U) :
          Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ)
        V * V = -V := by
      dsimp only
      rw [fromBlocks_multiply]
      simp only [sub_mul,mul_sub,one_mul,mul_one,neg_mul,mul_neg,hU,mul_zero,zero_mul]
      ext (i|i) (j|j) <;> simp
    exact hb _ ih

theorem split_direction (n : ℕ) :
    direction n = 1 + remove n + (remove n)ᵀ := by
  induction n with
  | zero => simp [direction_zero,remove_zero]
  | succ n ih =>
    have hb (U : Mat n) :
        let V := (fromBlocks U 0 1 (-1-U) :
          Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ)
        let G := 1 + U + Uᵀ
        fromBlocks G 1 1 (-G) = 1 + V + Vᵀ := by
      dsimp only
      ext (i|i) (j|j) <;> simp [Matrix.one_apply, eq_comm]
      ring
    rw [direction_succ,ih]
    exact hb (remove n)

theorem form (v w : Vec n) :
    v ⬝ᵥ (direction n *ᵥ w) =
      v ⬝ᵥ w + v ⬝ᵥ (remove n *ᵥ w) + w ⬝ᵥ (remove n *ᵥ v) := by
  rw [split_direction,add_mulVec,add_mulVec,one_mulVec,dotProduct_add,dotProduct_add]
  congr 1
  rw [dotProduct_mulVec,vecMul_transpose,dotProduct_comm]

theorem diag (u : Vec n) :
    u ⬝ᵥ (direction n *ᵥ u) = u ⬝ᵥ u + 2 * (u ⬝ᵥ (remove n *ᵥ u)) := by
  rw [form]
  ring

end
end Theory.KitaevCut.Arrow
