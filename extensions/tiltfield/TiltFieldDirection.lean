import OneFieldTest
import PositiveDirection

/-!
# Changing one creation amplitude gives a linear perturbation of the square
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevCut.TiltField
open Matrix Filter Set Join KitaevLimit OneField Split Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i m : ℕ} {t a r s p : ℝ}

noncomputable def raise : (n : ℕ) → ℕ → Mat n
  | 0,_ => 0
  | n+1,0 => (fromBlocks 0 0 1 0 : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ)
  | n+1,i+1 => pad (raise n i)

theorem nil (n i : ℕ) : raise n i * raise n i = 0 := by
  induction n generalizing i with
  | zero => simp [raise]
  | succ n ih =>
    cases i with
    | zero =>
      have e : (fromBlocks 0 0 1 0 : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ) *
          fromBlocks 0 0 1 0 = 0 := by
        rw [fromBlocks_multiply]
        simp
      exact e
    | succ i =>
      have e (A : Mat n) (h : A*A = 0) :
          (fromBlocks A 0 0 (-A) : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ) *
          fromBlocks A 0 0 (-A) = 0 := by
        rw [fromBlocks_multiply]
        simp [h]
      exact e _ (ih i)

theorem row_zero (n i : ℕ) (x : Cube n) : raise n i (vac n) x = 0 := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    cases i with
    | zero => cases x <;> rfl
    | succ i =>
      cases x with
      | inl x => exact ih i x
      | inr x => rfl

theorem combine (h : i < n) : raise n i + (raise n i)ᵀ = spin n i := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      have e : (fromBlocks 0 0 1 0 : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ) +
          (fromBlocks 0 0 1 0 : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ)ᵀ =
          fromBlocks 0 1 1 0 := by
        rw [fromBlocks_transpose,fromBlocks_add]
        simp
      exact e
    | succ i =>
      have e (A : Mat n) : pad A + (pad A)ᵀ = pad (A+Aᵀ) := by
        change (fromBlocks A 0 0 (-A) : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ) +
          (fromBlocks A 0 0 (-A) : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ)ᵀ =
          fromBlocks (A+Aᵀ) 0 0 (-(A+Aᵀ))
        rw [fromBlocks_transpose,fromBlocks_add]
        simp [add_comm]
      rw [raise,spin,e,ih (Nat.lt_of_succ_lt_succ h)]

theorem half (h : i < n) (u : Cube n → ℝ) :
    u ⬝ᵥ (spin n i *ᵥ u) = 2 * (u ⬝ᵥ (raise n i *ᵥ u)) := by
  rw [← combine h,add_mulVec,dotProduct_add,mulVec_transpose,dotProduct_comm u (u ᵥ* raise n i),← dotProduct_mulVec,two_mul]

def chargeAt (t r : ℝ) (n i : ℕ) : Mat n := D t n + r • raise n i
def slopeAt (t : ℝ) (n i : ℕ) : Mat n := D t n * raise n i + raise n i * D t n

theorem square_linear (t r : ℝ) (n i : ℕ) :
    chargeAt t r n i * chargeAt t r n i = D t n * D t n + r • slopeAt t n i := by
  simp only [chargeAt,slopeAt,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,nil,smul_zero]
  module

end
end Theory.KitaevCut.TiltField
