import TiltFieldDirection

/-!
# The coefficient of the field in two-by-two blocks
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevCut.TiltField
open Matrix Filter Set Join KitaevLimit OneField Split Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i m : ℕ} {t a r s p : ℝ}

theorem bump (h : i < n) :
    T n * raise n i + raise n i * T n = (if i = 0 then (1 : Mat n) else 0) := by
  cases n with
  | zero => omega
  | succ n =>
    cases i with
    | zero =>
      rw [ite_eq_left rfl]
      let X := (fromBlocks 0 1 1 0 : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ)
      let Y := (fromBlocks 0 0 1 0 : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ)
      change X * Y + Y * X = (1 : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ)
      unfold X Y
      rw [fromBlocks_multiply,fromBlocks_multiply,fromBlocks_add]
      simp
    | succ i =>
      rw [ite_eq_right (Nat.succ_ne_zero _)]
      have e (A : Mat n) :
          (fromBlocks 0 1 1 0 : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ) *
            fromBlocks A 0 0 (-A) + fromBlocks A 0 0 (-A) *
            (fromBlocks 0 1 1 0 : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ) = 0 := by
        rw [fromBlocks_multiply,fromBlocks_multiply,fromBlocks_add]
        simp
      exact e (raise n i)

theorem base (t : ℝ) (n : ℕ) : slopeAt t (n+1) 0 =
    (fromBlocks (t • 1) 0 ((-2:ℝ) • T n) (t • 1) :
      Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ) := by
  let Y := (fromBlocks 0 0 1 0 : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ)
  change P t 1 (D t n) (T n) * Y + Y * P t 1 (D t n) (T n) = _
  unfold Y P
  rw [fromBlocks_multiply,fromBlocks_multiply,fromBlocks_add]
  congr 1 <;> simp only [mul_zero,zero_mul,mul_one,one_mul,add_zero,zero_add]
  module

theorem layer (t : ℝ) (h : i < n) : slopeAt t (n+1) (i+1) =
    (fromBlocks (slopeAt t n i) 0 0 (slopeAt t n i +
      (if i = 0 then (2 : ℝ) else 0) • 1) :
      Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ) := by
  let Y := (fromBlocks (raise n i) 0 0 (-raise n i) : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ)
  change P t 1 (D t n) (T n) * Y + Y * P t 1 (D t n) (T n) = _
  have e : (if i = 0 then (2 : ℝ) else 0) • (1 : Mat n) =
      (2:ℝ) • (T n * raise n i + raise n i * T n) := by
    rw [bump h]
    split <;> simp
  unfold Y P
  rw [fromBlocks_multiply,fromBlocks_multiply,fromBlocks_add,e,slopeAt]
  congr 1 <;> simp only [mul_zero,zero_mul,mul_one,one_mul,add_zero,zero_add,
    mul_neg,neg_mul,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm] <;> module

end
end Theory.KitaevCut.TiltField
