import ReturnTest

/-!
# One integer polynomial of degree at most four times the square of the length
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Theory.KitaevCut.Return
open Splice _root_.Theory.KitaevCut.Localization Descent Walk Filter Matrix Join Set KitaevLimit
open scoped Topology Real Kronecker
noncomputable section

variable {m n k : ℕ} {e s t r a b p : ℝ}


open InverseMoment

def pencilMatrix (n : ℕ) : PMat n := shift n + ((n:Polynomial ℤ)+1) • (1 : PMat n)

def returns (n m : ℕ) : Polynomial ℤ :=
  let x := pencilMatrix n ^ m *ᵥ origin n
  x ⬝ᵥ x

def reference (n m : ℕ) : Polynomial ℤ :=
  (((n:Polynomial ℤ)+1)*(3+Polynomial.X)^2)^(2*m)

def witness (n : ℕ) : Polynomial ℤ :=
  reference n (n*n) - 4^n * returns n (n*n)

theorem eval_matrix (t : ℝ) (n : ℕ) :
    (evaluate t).mapMatrix (pencilMatrix n) = kernel t n := by
  rw [pencilMatrix,map_add,eval_shift,kernel]
  congr 1
  ext i j
  simp [Matrix.one_apply,apply_ite (evaluate t)]

theorem eval_returns (t : ℝ) (n m : ℕ) :
    evaluate t (returns n m) = count t n m := by
  simp only [returns,RingHom.map_dotProduct,eval_action,map_pow,eval_matrix,eval_origin,count]

theorem eval_reference (t : ℝ) (n m : ℕ) :
    evaluate t (reference n m) = mass t n ^ (2*m) := by
  simp [reference,eval_X,mass,map_ofNat]

theorem eval_witness (t : ℝ) (n : ℕ) :
    evaluate t (witness n) = mass t n ^ (2*(n*n)) - 4^n * count t n (n*n) := by
  simp [witness,eval_reference,eval_returns,map_ofNat]

theorem order_matrix (n : ℕ) : Order (pencilMatrix n) 1 := by
  intro i j
  rw [pencilMatrix,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  apply (Polynomial.natDegree_add_le _ _).trans
  refine max_le (order_shift n i j) ?_
  by_cases h : i = j
  · subst j
    have hi : (1:PMat n) i i = 1 := by simp
    rw [hi,mul_one]
    apply (Polynomial.natDegree_add_le _ _).trans
    simp
  · simp [h]

theorem bound_run (n m : ℕ) : Bound (pencilMatrix n ^ m *ᵥ origin n) m := by
  induction m with
  | zero => simpa using degree_origin n
  | succ m ih =>
    rw [pow_succ',← mulVec_mulVec,Nat.add_comm m 1]
    exact action_bound (order_matrix n) ih

theorem degree_returns (n m : ℕ) : (returns n m).natDegree ≤ 2*m := by
  rw [two_mul]
  exact dot_bound (bound_run n m) (bound_run n m)

theorem degree_reference (n m : ℕ) : (reference n m).natDegree ≤ 4*m := by
  have ha : ((n:Polynomial ℤ)+1).natDegree ≤ 0 :=
    (Polynomial.natDegree_add_le _ _).trans (by simp)
  have hb : ((3:Polynomial ℤ)+Polynomial.X).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (by simp)
  have hc := Polynomial.natDegree_mul_le (p := (n:Polynomial ℤ)+1)
    (q := ((3:Polynomial ℤ)+Polynomial.X)^2)
  rw [Polynomial.natDegree_pow] at hc
  rw [reference,Polynomial.natDegree_pow]
  apply le_trans (Nat.mul_le_mul_left _ hc)
  nlinarith

theorem degree_witness (n : ℕ) : (witness n).natDegree ≤ 4*(n*n) := by
  rw [witness]
  apply (Polynomial.natDegree_sub_le _ _).trans
  refine max_le (degree_reference n _) ?_
  apply Polynomial.natDegree_mul_le.trans
  simp only [Polynomial.natDegree_pow,Polynomial.natDegree_ofNat,mul_zero,zero_add]
  exact (degree_returns n _).trans (Nat.mul_le_mul_right _ (by decide))

end
end Theory.KitaevCut.Return
