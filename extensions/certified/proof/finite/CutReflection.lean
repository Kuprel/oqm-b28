import Kitaev.Cut.Criterion
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Exact reflection of the signed cut

The unnormalised Walsh transform with reversed partial sums exchanges the
first flip with the total parity and commutes with the signed charge.
We construct it without choosing coordinates or square roots.
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace Theory.KitaevCut.Reflection
open Matrix
noncomputable section

local notation "both" => (fromRows 1 1 : Matrix (Cube 0 ⊕ Cube 0) (Cube 0) ℝ)

/-- Append a last bit with the same coefficient in its two orientations. -/
def extend : ∀ n, Matrix (Cube (n+1)) (Cube n) ℝ
  | 0 => both
  | n+1 => fromBlocks (extend n) 0 0 (extend n)

def other (n : ℕ) := L (n+1) * extend n

theorem other_step (n : ℕ) : other (n+1) =
    (fromBlocks (other n) 0 0 (-(other n)) :
      Matrix (Cube (n+1) ⊕ Cube (n+1)) (Cube n ⊕ Cube n) ℝ) := by
  unfold other
  change fromBlocks (L (n+1)) 0 0 (-(L (n+1))) *
    fromBlocks (extend n) 0 0 (extend n) = _
  rw [fromBlocks_multiply]
  simp

theorem flip_extend (n : ℕ) : T (n+1) * extend n = extend n * T n := by
  cases n with
  | zero =>
    have h : (fromBlocks 0 1 1 0 : Matrix (Cube 0 ⊕ Cube 0) (Cube 0 ⊕ Cube 0) ℝ) * both =
        both * (1 : Matrix (Cube 0) (Cube 0) ℝ) := by
      simp [fromBlocks_mul_fromRows]
    exact h
  | succ n =>
    have h : (fromBlocks 0 1 1 0 : Matrix (Cube (n+1) ⊕ Cube (n+1)) (Cube (n+1) ⊕ Cube (n+1)) ℝ) *
        fromBlocks (extend n) 0 0 (extend n) =
        fromBlocks (extend n) 0 0 (extend n) *
          (fromBlocks 0 1 1 0 : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ) := by
      simp [fromBlocks_multiply]
    exact h

theorem anti (n : ℕ) : T (n+1) * L (n+1) = -(L (n+1) * T (n+1)) := by
  change (fromBlocks 0 1 1 0 * fromBlocks (L n) 0 0 (-L n) :
    Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ) =
    -(fromBlocks (L n) 0 0 (-L n) * fromBlocks 0 1 1 0)
  erw [fromBlocks_multiply, fromBlocks_multiply]
  ext (x|x) (y|y) <;> simp

theorem flip_other (n : ℕ) : T (n+1) * other n = -(other n * T n) := by
  rw [other, ← Matrix.mul_assoc, anti, Matrix.neg_mul, Matrix.mul_assoc,
    flip_extend, Matrix.mul_assoc]

theorem charge_extend (e : ℝ) : ∀ n, D e (n+1) * extend n =
    extend n * D e n + e • other n
  | 0 => by
    have h : P e 1 (D e 0) (T 0) * both =
        both * D e 0 + e • (fromBlocks (L 0) 0 0 (-L 0) * both) := by
      simp only [P, D, T, L, fromBlocks_mul_fromRows, fromRows_mul, Matrix.mul_one,
        Matrix.one_mul]
      ext (i|i) j <;> simp
      ring
    exact h
  | n+1 => by
    rw [other_step]
    have h : P e 1 (D e (n+1)) (T (n+1)) *
        fromBlocks (extend n) 0 0 (extend n) =
        fromBlocks (extend n) 0 0 (extend n) * P e 1 (D e n) (T n) +
        e • fromBlocks (other n) 0 0 (-(other n)) := by
      simp only [P, fromBlocks_multiply, Matrix.sub_mul, Matrix.mul_sub, Matrix.neg_mul,
        Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul, charge_extend e n, flip_extend n,
        Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, one_mul, Matrix.one_mul,
        Matrix.mul_one, fromBlocks_smul, fromBlocks_add, smul_zero, smul_neg]
      congr 1 <;> module
    exact h

theorem charge_other (e : ℝ) : ∀ n, D e (n+1) * other n =
    e • extend n - other n * D e n - (2:ℝ) • (other n * L n)
  | 0 => by
    have h : P e 1 (D e 0) (T 0) *
        (fromBlocks (L 0) 0 0 (-L 0) * both : Matrix (Cube 0 ⊕ Cube 0) (Cube 0) ℝ) =
        e • both - (fromBlocks (L 0) 0 0 (-L 0) * both) * D e 0 -
          (2:ℝ) • ((fromBlocks (L 0) 0 0 (-L 0) * both) * L 0) := by
      simp only [P, D, T, L, fromBlocks_mul_fromRows, fromRows_mul, Matrix.mul_one]
      ext (i|i) j <;> simp <;> ring
    exact h
  | n+1 => by
    rw [other_step]
    have h : P e 1 (D e (n+1)) (T (n+1)) * fromBlocks (other n) 0 0 (-other n) =
        e • fromBlocks (extend n) 0 0 (extend n) -
        fromBlocks (other n) 0 0 (-other n) * P e 1 (D e n) (T n) -
        (2:ℝ) • (fromBlocks (other n) 0 0 (-other n) * fromBlocks (L n) 0 0 (-L n)) := by
      simp only [P, fromBlocks_multiply, sub_eq_add_neg, Matrix.add_mul, Matrix.mul_add,
        Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul, charge_other e n, flip_other n,
        Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, one_mul, Matrix.one_mul, Matrix.mul_one,
        fromBlocks_smul, fromBlocks_add, fromBlocks_neg, smul_zero, smul_neg]
      congr 1 <;> module
    exact h

end
end Theory.KitaevCut.Reflection
