import WalkTest

/-!
# The affine matrix pencil over the integers

The quadratic terms cancel by the Clifford identity for the direction.
-/
set_option autoImplicit false
set_option maxHeartbeats 580000
namespace Theory.KitaevCut.Walk
open Splice _root_.Theory.KitaevCut.Localization Descent Filter Matrix Set KitaevLimit
open scoped Topology Real Kronecker
noncomputable section

variable {m n k : ℕ} {e s t r a b p : ℝ}

open InverseMoment

theorem pencil (t : ℝ) (n : ℕ) :
    step t n = step 0 n + t • (step 1 n - step 0 n) := by
  have ht := affine_arm t n
  have h₁ := affine_arm 1 n
  unfold step height
  rw [ht,h₁]
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_smul,direction_sq]
  module

def atInt (z : ℤ) (A : PMat n) : PMat n :=
  A.map fun p => Polynomial.C (p.eval z)

def scale (n : ℕ) (X : Polynomial ℤ) : Polynomial ℤ :=
  ((n:Polynomial ℤ)+1)*(8+6*X+X^2)

def symbol (n : ℕ) : PMat n :=
  scale n (Polynomial.X : Polynomial ℤ) • 1 - charge n * charge n

def shift (n : ℕ) : PMat n :=
  atInt 0 (symbol n) + (Polynomial.X : Polynomial ℤ) • (atInt 1 (symbol n) - atInt 0 (symbol n))

def delta (n : ℕ) : PMat n := atInt 1 (charge n) - atInt 0 (charge n)

theorem eval_atInt (t : ℝ) (z : ℤ) (A : PMat n) :
    (evaluate t).mapMatrix (atInt z A) = (evaluate (z:ℝ)).mapMatrix A := by
  ext i j
  change Polynomial.eval₂ (Int.castRingHom ℝ) t (Polynomial.C ((A i j).eval z)) =
    Polynomial.eval₂ (Int.castRingHom ℝ) ((Int.castRingHom ℝ) z) (A i j)
  rw [Polynomial.eval₂_C,Polynomial.eval₂_at_apply]

theorem eval_delta (t : ℝ) (n : ℕ) : (evaluate t).mapMatrix (delta n) = direction n := by
  rw [delta,map_sub,eval_atInt,eval_atInt,Int.cast_one,Int.cast_zero,eval_charge,
    eval_charge,affine_arm 1,one_smul,add_sub_cancel_left]

theorem eval_symbol (t : ℝ) (n : ℕ) :
    (evaluate t).mapMatrix (symbol n) = step t n := by
  rw [symbol,map_sub,map_mul,eval_charge,step]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.smul_apply,
    Matrix.one_apply,smul_eq_mul,map_mul,map_add,map_natCast,map_ofNat,map_pow,
    scale,height,eval_X,apply_ite (evaluate t),map_one,map_zero]

theorem eval_shift (t : ℝ) (n : ℕ) :
    (evaluate t).mapMatrix (shift n) = step t n := by
  have h : ∀ A : PMat n, (evaluate t).mapMatrix ((Polynomial.X : Polynomial ℤ) • A) =
      t • (evaluate t).mapMatrix A := by
    intro A
    ext i j
    simp [RingHom.mapMatrix_apply,eval_X]
  rw [shift,map_add,h,map_sub,eval_atInt,eval_atInt,Int.cast_one,Int.cast_zero,
    eval_symbol,eval_symbol,pencil t]

end
end Theory.KitaevCut.Walk
