import ConeTestCompare

/-!
# Integer evaluation in time proportional to the number of bits per entry
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.ConeTest
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Splice
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

def flipHead : ∀ n : ℕ, Cube n → Cube n
  | 0, i => i
  | _+1, .inl i => .inr i
  | _+1, .inr i => .inl i

def applyInt (a d : ℤ) : ∀ n : ℕ, (Cube n → ℤ) → Cube n → ℤ
  | 0, v, i => a * v i
  | n+1, v, .inl i =>
      applyInt a d n (fun j => v (.inl j)) i + a * v (.inr i)
  | n+1, v, .inr i => a * v (.inl i) -
      applyInt a d n (fun j => v (.inr j)) i - 2*d*v (.inr (flipHead n i))

def cast (v : Cube n → ℤ) : Cube n → ℝ := fun i => v i

theorem flipHead_apply (v : Cube n → ℝ) (i : Cube n) :
    (T n *ᵥ v) i = v (flipHead n i) := by
  cases n with
  | zero => simp [T,flipHead]
  | succ n =>
    erw [T,fromBlocks_mulVec]
    cases i <;> simp [flipHead] <;> rfl

theorem cast_arm {a d : ℤ} (ha : (a:ℝ) = d*t) (n : ℕ) (v : Cube n → ℤ) (i : Cube n) :
    (applyInt a d n v i : ℝ) = (d:ℝ) * (arm t n *ᵥ cast v) i := by
  induction n with
  | zero =>
    rw [arm_zero,smul_mulVec,one_mulVec,applyInt]
    simp [cast,ha,mul_assoc]
  | succ n ih =>
    erw [arm_succ,P,fromBlocks_mulVec]
    cases i with
    | inl i =>
      simp only [applyInt,Int.cast_add,Int.cast_mul,ih,one_mul,smul_mulVec,one_mulVec,
        Sum.elim_inl,Pi.add_apply,Pi.smul_apply,smul_eq_mul,ha]
      ring!
    | inr i =>
      simp only [applyInt,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,ih,one_mul,smul_mulVec,
        one_mulVec,sub_mulVec,neg_mulVec,Sum.elim_inr,Pi.add_apply,Pi.sub_apply,
        Pi.neg_apply,Pi.smul_apply,smul_eq_mul,flipHead_apply,ha]
      ring!

theorem cast_direction (n : ℕ) (v : Cube n → ℤ) (i : Cube n) :
    (applyInt 1 0 n v i : ℝ) = (direction n *ᵥ cast v) i := by
  induction n with
  | zero => simp [applyInt,direction_zero,cast]
  | succ n ih =>
    erw [direction_succ,fromBlocks_mulVec]
    cases i <;> simp only [applyInt,mul_zero,zero_mul,sub_zero,one_mul,Int.cast_sub,
      Int.cast_add,ih,one_mulVec,neg_mulVec,Sum.elim_inl,Sum.elim_inr,Pi.add_apply,
      Pi.neg_apply] <;> ring!

end
end Theory.KitaevCut.ConeTest
