import ReturnPaths

/-!
# A coefficient bound by telescoping the loss at each step
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Theory.KitaevCut.Return
open Splice _root_.Theory.KitaevCut.Localization Descent Walk Filter Matrix Join Set KitaevLimit
open scoped Topology Real Kronecker
noncomputable section

variable {m n k : ℕ} {e s t r a b p : ℝ}


open InverseMoment Polynomial

theorem kernel_eq (t : ℝ) (n : ℕ) :
    kernel t n = mass t n • 1 - arm t n * arm t n := by
  rw [kernel,step,sub_add_eq_add_sub,← add_smul]
  congr 2
  rw [mass,height]
  ring

theorem move (t : ℝ) (n m : ℕ) :
    arm t n * kernel t n ^ m = kernel t n ^ m * arm t n := by
  have h : Commute (arm t n) (kernel t n) := by
    show _ * _ = _ * _
    rw [kernel_eq,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,mul_one,one_mul,mul_assoc]
  exact h.pow_right m

theorem loss (n m : ℕ) :
    path (origin n) (m+1) = base n * path (origin n) m - Polynomial.X^2 * path (source n) m := by
  apply agrees
  intro t ht
  obtain ⟨_,hs⟩ := has_site ht n
  simp only [eval_path,eval_origin,map_sub,map_mul,map_pow,eval_X,
    eval_base,source,eval_action,eval_delta]
  rw [pow_succ',← mulVec_mulVec]
  nth_rw 1 [kernel_eq t n]
  rw [sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul,
    ← mulVec_mulVec,symm_dot hs.dsym,mulVec_mulVec,move,
    ← mulVec_mulVec,start,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    smul_eq_mul,← mul_assoc,← pow_two]

def remainder (n m : ℕ) : Polynomial ℤ :=
  Nat.rec (motive := fun _ => Polynomial ℤ) 0
    (fun j z => base n * z + path (source n) j) m

private theorem remainder_zero (n : ℕ) : remainder n 0 = 0 := rfl

private theorem remainder_succ (n m : ℕ) :
    remainder n (m+1) = base n * remainder n m + path (source n) m := rfl

theorem positive_remainder (n m : ℕ) : Positive (remainder n m) := by
  induction m with
  | zero => intro i; simp [remainder_zero]
  | succ m ih => exact ((positive_base n).mul ih).add (positive_path positive_source m)

theorem telescoping (n m : ℕ) :
    base n ^ m - path (origin n) m = Polynomial.X^2 * remainder n m := by
  induction m with
  | zero =>
    simp only [pow_zero,path,one_mulVec,remainder_zero,mul_zero]
    simp [origin]
  | succ m ih =>
    rw [pow_succ',loss,remainder_succ]
    linear_combination base n * ih

theorem defect (n m : ℕ) :
    reference n m - returns n m = Polynomial.X^2 * remainder n (2*m) := by
  rw [← even_path]
  exact telescoping n (2*m)

theorem bounded (n m i : ℕ) :
    0 ≤ (returns n m).coeff i ∧ (returns n m).coeff i ≤ (reference n m).coeff i := by
  refine ⟨positive_return _ _ _,?_⟩
  rw [← sub_nonneg,← coeff_sub,defect,pow_two]
  exact ((positive_X.mul positive_X).mul (positive_remainder n (2*m))) _

theorem first_two (n m i : ℕ) (hi : i < 2) :
    (returns n m).coeff i = (reference n m).coeff i := by
  apply Eq.symm
  rw [← sub_eq_zero,← coeff_sub]
  exact (X_pow_dvd_iff.mp ⟨_,defect n m⟩) i hi

end
end Theory.KitaevCut.Return
