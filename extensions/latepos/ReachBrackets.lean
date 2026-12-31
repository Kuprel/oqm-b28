import ReachExposure

/-!
# Local commutators for the two move types
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Reach
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

def drift (M : Mat n) := skew n * M - M * skew n

theorem drift_pair (n : ℕ) :
    drift (J (n+1)) = (fromBlocks ((-2:ℝ) • T n) ((2:ℝ) • 1)
      ((-2:ℝ) • 1) ((2:ℝ) • T n) :
      Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ) := by
  have e (S X : Mat n) (h : S * X + X * S = (2:ℝ) • (1 : Mat n)) :
      let U := (fromBlocks S 0 ((2:ℝ) • 1) (-S) :
        Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ)
      let J' := (fromBlocks 0 X X 0 : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ)
      U * J' - J' * U = fromBlocks ((-2:ℝ) • X) ((2:ℝ) • 1)
        ((-2:ℝ) • 1) ((2:ℝ) • X) := by
    dsimp only
    rw [fromBlocks_multiply,fromBlocks_multiply]
    simp only [neg_mul,mul_neg,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,
      mul_zero,zero_mul,zero_add,add_zero]
    rw [show S*X = _ from eq_sub_of_add_eq h]
    ext (i|i) (j|j) <;> simp
  rw [drift,skew_succ,J]
  exact e _ _ (skew_flip n)

theorem drift_plain (n : ℕ) :
    drift (plain (n+1)) = (fromBlocks (drift (plain n)) 0 ((8:ℝ) • (1-J n))
      (-drift (plain n) - (4:ℝ) • drift (J n)) :
      Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ) := by
  have e (S X A : Mat n) :
      let U := (fromBlocks S 0 ((2:ℝ) • 1) (-S) :
        Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ)
      let V := (fromBlocks (A+(4:ℝ) • 1) 0 0 (A+(4:ℝ) • X) :
        Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ)
      U * V - V * U = fromBlocks (S*A-A*S) 0 ((8:ℝ) • (1-X))
        (-(S*A-A*S) - (4:ℝ) • (S*X-X*S)) := by
    dsimp only
    rw [fromBlocks_multiply,fromBlocks_multiply]
    simp only [add_mul,mul_add,neg_mul,mul_neg,Matrix.smul_mul,Matrix.mul_smul,
      one_mul,mul_one,mul_zero,zero_mul,zero_add,add_zero,neg_zero]
    ext (i|i) (j|j) <;> simp <;> ring
  rw [drift,skew_succ,plain_eq]
  exact e _ _ _

def edge (n : ℕ) := drift (paint n) - (4:ℝ) • T n

theorem edge_succ (n : ℕ) :
    edge (n+1) = (fromBlocks (edge n) 0 0 (-edge n) :
      Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ) := by
  have e (S X B : Mat n) (h : S * X + X * S = (2:ℝ) • (1 : Mat n)) :
      let U := (fromBlocks S 0 ((2:ℝ) • 1) (-S) :
        Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ)
      let V := (fromBlocks (B+(4:ℝ) • 1) ((2:ℝ) • X) ((2:ℝ) • X) B :
        Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ)
      let P := S*B-B*S-(4:ℝ) • X
      U * V - V * U - (4:ℝ) • fromBlocks 0 1 1 0 = fromBlocks P 0 0 (-P) := by
    dsimp only
    rw [fromBlocks_multiply,fromBlocks_multiply]
    simp only [add_mul,mul_add,neg_mul,mul_neg,Matrix.smul_mul,Matrix.mul_smul,
      one_mul,mul_one,mul_zero,zero_mul,zero_add,add_zero]
    rw [show S*X = _ from eq_sub_of_add_eq h]
    ext (i|i) (j|j) <;> simp <;> ring
  rw [edge,drift,skew_succ,paint_eq,T]
  exact e _ _ _ (skew_flip n)

end
end Theory.KitaevCut.Reach
