import WalkGapIterate

/-!
# Bounding weighted return counts by the square of the sum of paths
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevPauli.Ring.WalkGap
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Endpoint Forward
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y w d M θ : ℝ} {l : ℕ}

def evaluated (s : ℝ) (n k : ℕ) := ∑ i ∈ Finset.range (k+1), D n k i * s^i

theorem evaluated_nonneg (hs : 0 ≤ s) (n k : ℕ) : 0 ≤ evaluated s n k :=
  Finset.sum_nonneg fun i _ => mul_nonneg (D_nonneg n k i) (pow_nonneg hs i)

theorem as_return (s : ℝ) (n k : ℕ) :
    evaluated s n k = back s n k / sites n ^ (k+1) := by
  rw [evaluated,back_formula,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [D_ratio,oneC,div_mul_eq_mul_div]

theorem sum_points (v : Config n → ℝ) : singles n ⬝ᵥ v = ∑ i, v (point i) := by
  simp only [singles,dotProduct,Finset.sum_mul,ite_mul,one_mul,zero_mul]
  rw [Finset.sum_comm]
  simp

theorem joined (s : ℝ) (n k l : ℕ) :
    path s n k ⬝ᵥ path s n l = sites n * evaluated s n (k+l) := by
  have h := sites_pos n
  have eq : fromOne s n k ⬝ᵥ fromOne s n l = back s n (k+l) := by
    rw [back,← sum_points,fromOne,fromOne,fromOne,pow_add,← mulVec_mulVec,
      dotProduct_mulVec (singles n),← mulVec_transpose,transpose_pow,kernel_symm]
  rw [path,path,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,eq,
    as_return,pow_succ,pow_add]
  field_simp

theorem triangle {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) (k : ℕ) :
    ∑ l ∈ Finset.range k, ((l:ℝ)+1)*f l ≤
      ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k, f (i+j) := by
  calc
    _ = ∑ l ∈ Finset.range k, ∑ i ∈ Finset.range (l+1), f (i+(l-i)) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      calc
        _ = ∑ _i ∈ Finset.range (l+1), f l := by simp
        _ = _ := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have := Finset.mem_range.mp hi
          rw [Nat.add_sub_of_le (by omega : i ≤ l)]
    _ = ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range (k-i), f (i+j) :=
      Finset.sum_range_diag_flip k (fun i j => f (i+j))
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le _ _))
        fun j _ _ => hf _

theorem return_moment (hs : 0 ≤ s) (n k : ℕ) :
    sites n * (∑ l ∈ Finset.range k, ((l:ℝ)+1)*evaluated s n l) ≤
    accum s n k ⬝ᵥ accum s n k := by
  apply le_trans (mul_le_mul_of_nonneg_left
    (triangle (evaluated_nonneg hs n) k) (sites_pos n).le)
  simp only [accum,sum_dotProduct,dotProduct_sum,joined,Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i j => sites n * evaluated s n (i+j))]

end
end Theory.KitaevPauli.Ring.WalkGap
