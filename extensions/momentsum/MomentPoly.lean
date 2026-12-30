import MomentTest

/-!
# An integer polynomial at each length
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Theory.KitaevCut.InverseMoment
open Splice Matrix Join Set KitaevLimit
open scoped Topology Real
noncomputable section

variable {m n : ℕ} {e s t r : ℝ}
variable {a b x y z k p : ℝ}

abbrev PMat (n : ℕ) := Matrix (Cube n) (Cube n) (Polynomial ℤ)

def flip : ∀ n : ℕ, PMat n
  | 0 => 1
  | n+1 => (fromBlocks 0 1 1 0 : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) (Polynomial ℤ))

def charge (n : ℕ) : PMat n :=
  Nat.rec (motive := PMat) ((Polynomial.X : Polynomial ℤ) • (1 : PMat 0))
    (fun k c => (fromBlocks c ((Polynomial.X : Polynomial ℤ) • (1 : PMat k))
      ((Polynomial.X : Polynomial ℤ) • (1 : PMat k)) (-c - (2 : Polynomial ℤ) • flip k) :
      Matrix (Cube k ⊕ Cube k) (Cube k ⊕ Cube k) (Polynomial ℤ))) n

def test (n : ℕ) : Polynomial ℤ :=
  2^n * ((charge n).det^2)^(n+1) -
    ∑ i : Cube n, ∑ j : Cube n, (((charge n).adjugate ^ (n+1)) j i)^2

def evaluate (t : ℝ) : Polynomial ℤ →+* ℝ :=
  Polynomial.eval₂RingHom (Int.castRingHom ℝ) t

theorem eval_X (t : ℝ) : evaluate t Polynomial.X = t := by simp [evaluate]

theorem eval_flip (t : ℝ) (n : ℕ) :
    (evaluate t).mapMatrix (flip n) = T n := by
  cases n with
  | zero => simp [flip,T]
  | succ n =>
    rw [flip,T]
    erw [RingHom.mapMatrix_apply,fromBlocks_map]
    ext (i|i) (j|j) <;> simp [Matrix.one_apply]

theorem eval_charge (t : ℝ) (n : ℕ) :
    (evaluate t).mapMatrix (charge n) = arm t n := by
  induction n with
  | zero =>
    rw [show charge 0 = (Polynomial.X : Polynomial ℤ) • (1 : PMat 0) from rfl,arm_zero]
    ext
    simp [RingHom.mapMatrix_apply, Matrix.one_apply,eval_X,apply_ite (evaluate t)]
  | succ n ih =>
    rw [arm_succ,P,← ih,← eval_flip t]
    unfold charge
    simp only
    erw [RingHom.mapMatrix_apply,fromBlocks_map]
    ext (i|i) (j|j) <;> simp [RingHom.mapMatrix_apply,Matrix.one_apply,eval_X,apply_ite (evaluate t),map_ofNat]

theorem eval_power (n : ℕ) (t : ℝ) (i j : Cube n) :
    evaluate t (((charge n).adjugate ^ (n+1)) j i) =
      ((arm t n).adjugate ^ (n+1)) j i := by
  change ((evaluate t).mapMatrix ((charge n).adjugate ^ (n+1))) j i = _
  rw [map_pow,RingHom.map_adjugate,eval_charge]

theorem eval_test (n : ℕ) (t : ℝ) : evaluate t (test n) = obstruction t n := by
  rw [test,map_sub,map_mul,map_pow,map_ofNat,map_pow,map_pow,RingHom.map_det,eval_charge]
  simp only [map_sum,map_pow,eval_power]
  rw [obstruction,total]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [q,mulVec_single_one,dotProduct,col_apply,pow_two]

end
end Theory.KitaevCut.InverseMoment
