import ReturnDefect

/-!
# Strict positivity of each coefficient on the full support
-/
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace Theory.KitaevCut.Return
open Splice _root_.Theory.KitaevCut.Localization Descent Walk Filter Matrix Join Set KitaevLimit
open scoped Topology Real Kronecker
noncomputable section

variable {m n k : ℕ} {e s t r a b p : ℝ}


open InverseMoment Polynomial

theorem vacuum_cost (t : ℝ) (n : ℕ) :
    q (arm t n) (blank n) = t^2*((n:ℝ)+1) := by
  have hu : blank n ⬝ᵥ blank n = 1 := by simp [blank]
  rw [q,start,smul_dotProduct,dotProduct_smul,symm_dot (direction_symm n),
    mulVec_mulVec,direction_sq,smul_mulVec,one_mulVec]
  simp only [smul_dotProduct,hu,smul_eq_mul]
  ring

theorem diagonal_dominates (n : ℕ) :
    Positive (pencilMatrix n (vac n) (vac n) - (Polynomial.X + 1)) := by
  apply positive_affine
  · apply (natDegree_sub_le _ _).trans
    refine max_le (order_matrix _ _ _) ?_
    exact (natDegree_add_le _ _).trans (by simp)
  intro t ht
  have hu : blank n ⬝ᵥ blank n = 1 := by simp [blank]
  have h := expansion ht (blank n)
  rw [vacuum_cost,hu,blank,single_one_dotProduct,mulVec_single_one] at h
  rw [map_sub,map_add,InverseMoment.eval_X,map_one]
  change 0 ≤ (evaluate t).mapMatrix (pencilMatrix n) (vac n) (vac n) - (t+1)
  rw [eval_matrix]
  change kernel t n (vac n) (vac n) = _ at h
  rw [h,mass]
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

theorem no_move (n m : ℕ) :
    Positive (path (origin n) (m+1) - (Polynomial.X + 1)*path (origin n) m) := by
  let x := pencilMatrix n ^ m *ᵥ origin n
  let v := fun i => pencilMatrix n (vac n) i - (Polynomial.X+1)*origin n i
  have hv : ∀ i, Positive (v i) := by
    intro i
    by_cases h : i = vac n
    · simpa [v,h,origin] using diagonal_dominates n
    · simpa [v,origin,h] using matrix_positive (vac n) i
  have ha := positive_dot hv (positive_action positive_origin m)
  have eq : v ⬝ᵥ x = (pencilMatrix n *ᵥ x) (vac n) -
      (Polynomial.X+1)*(origin n ⬝ᵥ x) := by
    simp only [v,dotProduct,Matrix.mulVec,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc]
  change Positive (v ⬝ᵥ x) at ha
  rw [eq] at ha
  rw [path,path,pow_succ',← mulVec_mulVec]
  simpa only [x,origin,single_one_dotProduct] using ha

theorem lower (n m : ℕ) : Positive (path (origin n) m - (Polynomial.X+1)^m) := by
  induction m with
  | zero =>
    intro i
    simp only [path,pow_zero,one_mulVec]
    simp [origin]
  | succ m ih =>
    have hh := (no_move n m).add ((positive_X.add positive_one).mul ih)
    convert hh using 1
    rw [pow_succ']
    ring

theorem positive_coeff (n m i : ℕ) (hi : i ≤ 2*m) : 0 < (returns n m).coeff i := by
  have h := lower n (2*m) i
  rw [even_path,coeff_sub,coeff_X_add_one_pow] at h
  exact (show (0:ℤ) < ((2*m).choose i:ℤ) by exact_mod_cast Nat.choose_pos hi).trans_le
    (sub_nonneg.mp h)

end
end Theory.KitaevCut.Return
