import ProductSecant

/-!
# Two fixed integer matrices and the comparison form
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Theory.KitaevCut.Products
open _root_.Theory.KitaevCut.Localization Filter Matrix Join Set KitaevLimit
open scoped Topology Real
noncomputable section

variable {m n k i j : ℕ} {a b r s t c d p : ℝ}

abbrev IMat (n : ℕ) := Matrix (Cube n) (Cube n) ℤ
abbrev Vec (n : ℕ) := Cube n → ℤ

def flip : ∀ n, IMat n
  | 0 => 1
  | n+1 => (fromBlocks 0 1 1 0 : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℤ)

def charge (z : ℤ) (n : ℕ) : IMat n :=
  Nat.rec (motive := IMat) ((z-1) • (1 : IMat 0))
    (fun j h => (fromBlocks h (z • 1) (z • 1) (-h - (2:ℤ) • flip j) :
      Matrix (Cube j ⊕ Cube j) (Cube j ⊕ Cube j) ℤ)) n

def point (z : ℤ) (n : ℕ) : IMat n :=
  (4*(n:ℤ)+1+(4*n+2)*z+(n+1)*z^2) • 1 - charge z n * charge z n

def left (n : ℕ) : IMat n := point 0 n

def right (n : ℕ) : IMat n := point 1 n - point 0 n

def gap (n : ℕ) : IMat n := charge 1 n - charge 0 n - charge 0 n - (2:ℤ) • 1

abbrev coe := Int.castRingHom ℝ

theorem lift_scale (z : ℤ) (n : ℕ) : coe.mapMatrix (z • (1 : IMat n)) =
    (z:ℝ) • (1 : Mat n) := by
  ext i j
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.smul_apply]
  simp [coe,Matrix.one_apply]

theorem lift_flip (n : ℕ) : coe.mapMatrix (flip n) = T n := by
  cases n with
  | zero => simp [flip,T]
  | succ n =>
    rw [flip,T]
    erw [RingHom.mapMatrix_apply,fromBlocks_map]
    ext (i|i) (j|j) <;> simp [Matrix.one_apply,coe]

theorem lift_charge (z : ℤ) (n : ℕ) : coe.mapMatrix (charge z n) = D (z:ℝ) n := by
  induction n with
  | zero =>
    rw [show charge z 0 = (z-1) • (1 : IMat 0) from rfl,lift_scale,D]
    push_cast
    rfl
  | succ n ih =>
    rw [D,P,← ih,← lift_flip,one_mul]
    unfold charge
    simp only
    erw [RingHom.mapMatrix_apply,fromBlocks_map]
    ext (i|i) (j|j) <;> simp only [RingHom.mapMatrix_apply,Matrix.map_apply,
      fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,
      Matrix.sub_apply,Matrix.neg_apply,Matrix.smul_apply] <;> simp [Matrix.one_apply,coe]

theorem lift_point (z : ℤ) (n : ℕ) : coe.mapMatrix (point z n) = step (z:ℝ) n := by
  rw [point,map_sub,lift_scale,map_mul,lift_charge,step,height]
  push_cast
  rfl

theorem lift_gap (n : ℕ) : coe.mapMatrix (gap n) = form n := by
  rw [gap,map_sub,map_sub,map_sub,lift_scale,lift_charge,lift_charge,Int.cast_one,Int.cast_zero,
    affine 1 0,sub_zero,one_smul,add_sub_cancel_left,form]
  norm_num

theorem lift_step (t : ℝ) (n : ℕ) :
    step t n = coe.mapMatrix (left n) + t • coe.mapMatrix (right n) := by
  rw [left,right,map_sub,lift_point,lift_point,Int.cast_one,Int.cast_zero]
  have ht := affine t 0 n
  have h₁ := affine 1 0 n
  unfold step height
  rw [ht,h₁]
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_smul,direction_sq]
  module


end
end Theory.KitaevCut.Products
