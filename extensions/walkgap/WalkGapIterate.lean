import WalkGapCost

/-!
# Walking from all singly occupied configurations
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevPauli.Ring.WalkGap
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Endpoint Forward
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y w d M θ : ℝ} {l : ℕ}

def path (s : ℝ) (n k : ℕ) := (sites n ^ k)⁻¹ • fromOne s n k

def accum (s : ℝ) (n k : ℕ) := ∑ i ∈ Finset.range k, path s n i

theorem path_zero (s : ℝ) (n : ℕ) : path s n 0 = singles n := by
  simp [path,fromOne]

theorem path_next (s : ℝ) (n k : ℕ) :
    kernel s n *ᵥ path s n k = sites n • path s n (k+1) := by
  have h := (sites_pos n).ne'
  rw [path,path,fromOne,fromOne,mulVec_smul,mulVec_mulVec,← pow_succ',
    pow_succ (sites n),smul_smul,_root_.mul_inv_rev,← mul_assoc,mul_inv_cancel₀ h,one_mul]

theorem path_positive (hs : 0 ≤ s) (n k : ℕ) (u : Config n) : 0 ≤ path s n k u := by
  have h := sites_pos n
  have hp (v : Config n) : 0 ≤ singles n v :=
    Finset.sum_nonneg fun i _ => by split <;> norm_num
  rw [path,Pi.smul_apply,smul_eq_mul,fromOne,mulVec,dotProduct]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun v _ =>
    mul_nonneg (entries_pow (kernel_nonneg hs n) k u v) (hp v))

theorem accum_positive (hs : 0 ≤ s) (n k : ℕ) (u : Config n) : 0 ≤ accum s n k u := by
  rw [accum,Finset.sum_apply]
  exact Finset.sum_nonneg fun i _ => path_positive hs n i u

theorem accum_eq (s : ℝ) (n k : ℕ) :
    kernel s n *ᵥ accum s n k =
      sites n • (accum s n k - singles n + path s n k) := by
  induction k with
  | zero => simp [accum,path_zero]
  | succ k ih =>
    have h : accum s n (k+1) = accum s n k + path s n k := Finset.sum_range_succ _ _
    rw [h,mulVec_add,ih,path_next,← smul_add]
    congr 1
    abel

theorem accum_test (hs : 0 ≤ s) (n k : ℕ) :
    sites n * (accum s n k ⬝ᵥ accum s n k - accum s n k ⬝ᵥ singles n) ≤
    accum s n k ⬝ᵥ (kernel s n *ᵥ accum s n k) := by
  rw [accum_eq,dotProduct_smul,smul_eq_mul,dotProduct_add,dotProduct_sub]
  apply mul_le_mul_of_nonneg_left _ (sites_pos n).le
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun u _ => mul_nonneg
    (accum_positive hs n k u) (path_positive hs n k u))

theorem path_mass (hs : 0 ≤ s) (n k : ℕ) :
    ∑ u, path s n k u ≤ (1+3*s)^k * sites n := by
  induction k with
  | zero => simp [path_zero,mass_singles]
  | succ k ih =>
    apply le_of_mul_le_mul_left _ (sites_pos n)
    calc
      _ = ∑ u, (kernel s n *ᵥ path s n k) u := by
        simp only [path_next,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      _ ≤ sites n * (1+3*s) * ∑ u, path s n k u := by
        simp only [mulVec,dotProduct]
        rw [Finset.sum_comm,Finset.mul_sum]
        refine Finset.sum_le_sum fun u _ => ?_
        rw [← Finset.sum_mul]
        apply mul_le_mul_of_nonneg_right _ (path_positive hs n k u)
        have e (i : Config n) : kernel s n i u = kernel s n u i :=
          congrFun (congrFun (kernel_symm s n) u) i
        simp only [e]
        exact step_sum hs u
      _ ≤ _ := by
        have h := sites_pos n
        rw [pow_succ]
        linarith only [mul_le_mul_of_nonneg_left ih
          (by positivity : 0 ≤ sites n * (1+3*s))]

theorem accum_mass (hs : 0 ≤ s) (n k : ℕ) :
    ∑ u, accum s n k u ≤ k * (1+3*s)^k * sites n := by
  simp only [accum,Finset.sum_apply]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _ ∈ Finset.range k, (1+3*s)^k * sites n := by
      refine Finset.sum_le_sum fun i hi => (path_mass hs n i).trans ?_
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith)
        (Finset.mem_range.mp hi).le) (sites_pos n).le
    _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_assoc]

end
end Theory.KitaevPauli.Ring.WalkGap
