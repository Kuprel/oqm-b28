import ArrowShift

/-!
# The directed perturbation of the square
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Arrow
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

def rate (n : ℕ) (t : ℝ) := 4*(n:ℝ)-2 + 2*((n:ℝ)+1)*t

theorem at_zero (n : ℕ) :
    D 0 n * skew n + skew n * D 0 n =
      (4*(n:ℝ)-2) • (1 : Mat n) - (4:ℝ) • forward n := by
  induction n with
  | zero =>
    simp only [D,skew,remove_zero,forward_zero,Nat.cast_zero,smul_zero,add_zero,mul_one,one_mul]
    module
  | succ n ih =>
    have hb (Y S X C : Mat n)
        (hY : Y * S + S * Y = (4*(n:ℝ)-2) • (1 : Mat n) - (4:ℝ) • C)
        (hX : S * X + X * S = (2:ℝ) • (1 : Mat n)) :
        let V := (fromBlocks S 0 ((2:ℝ) • 1) (-S) :
          Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ)
        let F := (fromBlocks (1+C) 0 X C : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ)
        let Z := P 0 1 Y X
        Z * V + V * Z = (4*(↑(n+1:ℕ):ℝ)-2) • 1 - (4:ℝ) • F := by
      dsimp only [P]
      rw [fromBlocks_multiply,fromBlocks_multiply]
      simp only [sub_mul,mul_sub,neg_mul,mul_neg,neg_neg,Matrix.smul_mul,Matrix.mul_smul,
        one_mul,mul_one,mul_zero,zero_mul,zero_smul,zero_add,add_zero,Nat.cast_succ]
      rw [show Y*S = (4*(n:ℝ)-2) • (1 : Mat n) - (4:ℝ) • C - S*Y from eq_sub_of_add_eq hY,
        show S*X = (2:ℝ) • (1 : Mat n) - X*S from eq_sub_of_add_eq hX]
      ext (i|i) (j|j) <;> by_cases hij : i = j <;> simp [hij] <;> ring
    rw [D,skew_succ,forward_succ]
    exact hb _ _ _ _ ih (skew_flip n)

theorem charge (n : ℕ) (t : ℝ) :
    D t n * skew n + skew n * D t n =
      rate n t • (1 : Mat n) - (4:ℝ) • forward n := by
  rw [affine t 0,sub_zero,add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,rate]
  rw [show D 0 n * skew n = _ from eq_sub_of_add_eq (at_zero n),
      show direction n * skew n = _ from eq_sub_of_add_eq (skew_direction n)]
  module

theorem square (n : ℕ) (t z : ℝ) :
    let M := D t n + z • skew n
    M * M = D t n * D t n + (z * rate n t + z^2) • (1 : Mat n)
      - (4*z) • forward n := by
  dsimp only
  simp only [add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,skew_square]
  rw [show D t n * skew n = _ from eq_sub_of_add_eq (charge n t)]
  module

end
end Theory.KitaevCut.Arrow
