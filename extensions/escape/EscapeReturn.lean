import EscapeTarget

/-! A bound on the total number of returns and a squared norm for later insertions. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.Escape
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Duo FirstHit
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
open Polynomial

def visits (s : ℝ) (n k : ℕ) := ∑ i ∈ Finset.range k, mat s n ^ i *ᵥ singles n

theorem symmetric (s : ℝ) (n : ℕ) : (mat s n)ᵀ = mat s n := by
  rw [mat,transpose_smul,kernel_symm]

theorem against (x : Config n → ℝ) :
    singles n ⬝ᵥ x = ∑ i : Site n, x (point i) := by
  simp only [dotProduct,singles,Finset.sum_mul,ite_mul,one_mul,zero_mul]
  rw [Finset.sum_comm]
  simp

theorem return_bound (n k : ℕ) :
    singles n ⬝ᵥ mat 0 n ^ k *ᵥ singles n ≤ (n+3:ℝ)*(10 * rate n ^ k + floorError n) := by
  rw [against]
  have h := Finset.sum_le_card_nsmul Finset.univ _ _ (fun i _ => unmarked k (point (n:=n) i))
  rw [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  push_cast at h
  exact h

theorem geom (n k : ℕ) : (∑ i ∈ Finset.range k, rate n ^ i) ≤ 20*(n+3:ℝ) := by
  have h := geom_sum_mul (rate n) k
  have h' : rate n - 1 = -(1/(20*(n+3:ℝ))) := by rw [rate]; ring
  rw [h',mul_neg,← mul_div_assoc,mul_one] at h
  have he : (∑ i ∈ Finset.range k, rate n ^ i) / (20*(n+3:ℝ)) ≤ 1 := by
    linarith [pow_nonneg (rate_nn n) k]
  rw [div_le_iff₀ (by positivity),one_mul] at he
  exact he

theorem visits_bound (n k : ℕ) :
    singles n ⬝ᵥ visits 0 n k ≤ (n+3:ℝ)*(200*(n+3:ℝ) + k*floorError n) := by
  rw [visits,dotProduct_sum]
  have h := Finset.sum_le_sum (s:=Finset.range k) (fun j _ => return_bound n j)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  linarith [geom n k]

theorem join (s : ℝ) (n i j : ℕ) :
    (mat s n ^ i *ᵥ singles n) ⬝ᵥ (mat s n ^ j *ᵥ singles n) =
    singles n ⬝ᵥ mat s n ^ (i+j) *ᵥ singles n := by
  rw [pow_add,← mulVec_mulVec,dotProduct_mulVec (singles n),← mulVec_transpose,transpose_pow,symmetric]

theorem norm_bound (n k : ℕ) :
    visits 0 n k ⬝ᵥ visits 0 n k ≤ (n+3:ℝ)*(4000*(n+3:ℝ)^2 + k^2*floorError n) := by
  rw [visits,sum_dotProduct]
  simp only [dotProduct_sum, join]
  have h := Finset.sum_le_sum (s:=Finset.range k) fun i _ =>
    Finset.sum_le_sum (s:=Finset.range k) fun j _ => return_bound n (i+j)
  refine h.trans ?_
  simp only [pow_add,← mul_assoc,← Finset.mul_sum,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have h0 : 0 ≤ ∑ i ∈ Finset.range k, rate n ^ i :=
    Finset.sum_nonneg fun _ _ => pow_nonneg (rate_nn n) _
  have hx := mul_le_mul (geom n k) (geom n k) h0 (by positivity)
  simp only [← Finset.sum_mul,← Finset.mul_sum]
  linarith only [mul_le_mul_of_nonneg_left hx (show 0 ≤ (n+3:ℝ) by positivity)]

end
end Theory.KitaevPauli.Ring.Escape
