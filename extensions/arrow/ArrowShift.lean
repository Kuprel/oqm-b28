import ArrowCopy

/-!
# An involution and its anticommutator with the cut charge
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Arrow
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

def skew (n : ℕ) : Mat n := 1 + (2:ℝ) • remove n

theorem skew_succ (n : ℕ) :
    skew (n+1) = (fromBlocks (skew n) 0 ((2:ℝ) • 1) (-skew n) :
      Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ) := by
  have hb (U : Mat n) :
      let V := (fromBlocks U 0 1 (-1-U) : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ)
      let S := 1 + (2:ℝ) • U
      1 + (2:ℝ) • V = fromBlocks S 0 ((2:ℝ) • 1) (-S) := by
    dsimp only
    ext (i|i) (j|j) <;> simp [Matrix.one_apply]
    ring
  exact hb (remove n)

theorem skew_square (n : ℕ) : skew n * skew n = 1 := by
  simp only [skew,add_mul,mul_add,mul_one,one_mul,Matrix.smul_mul,
    Matrix.mul_smul,remove_square]
  module

theorem skew_flip (n : ℕ) : skew n * T n + T n * skew n = (2:ℝ) • (1 : Mat n) := by
  simp only [skew,add_mul,mul_add,mul_one,one_mul,Matrix.smul_mul,Matrix.mul_smul]
  rw [show remove n * T n = 1 - T n - T n * remove n from
        eq_sub_of_add_eq (remove_flip n)]
  module

theorem skew_form (u : Vec n) :
    u ⬝ᵥ (skew n *ᵥ u) = u ⬝ᵥ (direction n *ᵥ u) := by
  rw [skew,add_mulVec,smul_mulVec,one_mulVec,dotProduct_add,dotProduct_smul,diag]
  rfl

theorem skew_direction (n : ℕ) :
    direction n * skew n + skew n * direction n = (2*((n:ℝ)+1)) • (1 : Mat n) := by
  have e : skew n + (skew n)ᵀ = (2:ℝ) • direction n := by
    rw [skew,split_direction,transpose_add,transpose_smul,transpose_one]
    module
  have sq : (skew n)ᵀ * (skew n)ᵀ = 1 := by
    rw [← transpose_mul,skew_square,transpose_one]
  rw [show (skew n)ᵀ = (2:ℝ) • direction n - skew n from eq_sub_of_add_eq' e] at sq
  simp only [sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,direction_sq,skew_square] at sq
  linear_combination (norm := module) - (1/2:ℝ) • sq

end
end Theory.KitaevCut.Arrow
