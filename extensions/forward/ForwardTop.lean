import ForwardIdle

/-!
# Lower bounds for paths with every step marked

Split at the midpoint and use Cauchy–Schwarz. The one-step count doubles
the unmarked count. Squaring gives the bounds at two and four steps.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Theory.KitaevPauli.Ring.Forward
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Endpoint
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

open Polynomial

def marked (n : ℕ) := kernel 1 n - kernel 0 n

theorem marked_symm (n : ℕ) : (marked n)ᵀ = marked n := by
  rw [marked,transpose_sub,kernel_symm,kernel_symm]

theorem top_use (n k : ℕ) (w : Config n) :
    ((table n k w).coeff k:ℝ) = ((marked n)^k *ᵥ (fun _ => 1)) w := by
  induction k generalizing w with
  | zero => simp [table]
  | succ k ih =>
    rw [table,finsetSum_coeff,Nat.cast_sum,pow_succ',← mulVec_mulVec]
    generalize he : (marked n)^k *ᵥ (fun _ => 1) = v
    rw [marked,sub_mulVec,Pi.sub_apply,kernel_row,kernel_row,← Finset.sum_sub_distrib]
    have hd (u : Config n) : (table n k u).coeff (k+1) = 0 :=
      coeff_eq_zero_of_natDegree_lt ((table_degree n k u).trans_lt (Nat.lt_succ_self k))
    have hv (u : Config n) : ((table n k u).coeff k:ℝ) = v u := by rw [ih,he]
    apply Finset.sum_congr rfl
    intro j _
    unfold advance idle jump
    split <;> simp only [coeff_add,coeff_X_mul,hd,zero_add,Nat.cast_add,hv] <;> ring

theorem top_sum (n k : ℕ) :
    allC n k k = ∑ i, ((marked n)^k *ᵥ (fun _ => 1)) i := by
  rw [allC,count,polynomial,finsetSum_coeff,Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => top_use n k i

theorem top_total (n k : ℕ) : allC n k k = total ((marked n)^k) := by
  rw [top_sum]
  simp [mulVec,dotProduct,total]

theorem top_square (n k : ℕ) :
    allC n k k ^ 2 ≤ (2:ℝ)^(n+2) * allC n (2*k) (2*k) := by
  rw [top_sum,top_total n (2*k),midpoint (marked_symm _)]
  simpa [states] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Config n))
    (fun _ => (1:ℝ)) ((marked n)^k *ᵥ (fun _ => 1))

theorem top_mono (n k : ℕ) : sites n * allC n k k ≤ allC n (k+1) (k+1) := by
  let v := (marked n)^k *ᵥ (fun _ => 1)
  have hv (u : Config n) : 0 ≤ v u := by
    change 0 ≤ ((marked n)^k *ᵥ (fun _ => 1)) u
    rw [← top_use]
    positivity
  have h (u : Config n) : sites n ≤ (marked n *ᵥ (fun _ => 1)) u := by
    rw [marked,sub_mulVec,Pi.sub_apply,kernel_row,kernel_row,← Finset.sum_sub_distrib]
    have hs : sites n = ∑ _ : Fin (n+3), (1:ℝ) := by simp [sites]
    rw [hs]
    apply Finset.sum_le_sum
    intro j _
    unfold idle jump
    split <;> norm_num
  have e : ∑ i, (marked n *ᵥ v) i = ∑ i, (marked n *ᵥ (fun _ => 1)) i * v i := by
    change ∑ i, (marked n *ᵥ v) i = (marked n *ᵥ (fun _ => 1)) ⬝ᵥ v
    conv_rhs => rw [← marked_symm n,mulVec_transpose,← dotProduct_mulVec]
    simp [dotProduct]
  rw [top_sum,top_sum,pow_succ',← mulVec_mulVec,Finset.mul_sum]
  change ∑ i, sites n * v i ≤ ∑ i, (marked n *ᵥ v) i
  rw [e]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (hv i)


end
end Theory.KitaevPauli.Ring.Forward
