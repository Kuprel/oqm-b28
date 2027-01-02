import InsertionsFirst

/-! Normalize by the choices of starting singleton and of a site at each step. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.Insertions
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Duo FirstHit Escape
open Returns hiding visits
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
open Polynomial

variable {s d : ℝ} {A B : Table n} {x y : Config n → ℝ}

def retMass (s : ℝ) (n k : ℕ) := (singles n ⬝ᵥ mat s n ^ k *ᵥ singles n) / (n+3:ℝ)

theorem ret_nn (hs : 0 ≤ s) (n k : ℕ) : 0 ≤ retMass s n k := by
  rw [retMass,against]
  exact div_nonneg (Finset.sum_nonneg fun i _ =>
    positive_vec (positive_pow (pos_mat hs n) k) (nonneg_singles n) (point i)) (by positivity)

theorem ret_plug (s : ℝ) (n k : ℕ) :
    retMass s n k = plug s s (ends n k) / (n+3:ℝ)^(k+1) := by
  rw [retMass,against,mat,_root_.smul_pow,smul_mulVec,ends_plug,pinned]
  simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,same_iters]
  rw [inv_pow,pow_succ]
  field_simp

theorem total (s : ℝ) (n k : ℕ) :
    (∑ j ∈ Finset.range k, retMass s n j) = (singles n ⬝ᵥ visits s n k) / (n+3:ℝ) := by
  simp only [retMass,visits,dotProduct_sum,Finset.sum_div]

theorem marked_budget (hs : 0 ≤ s) (hk : 12*k*s ≤ 1) (hn : 256 ≤ n) (ht : k ≤ (n+3)^2) :
    (∑ j ∈ Finset.range k, (retMass s n j - retMass 0 n j)) ≤ 18005*s*(n+3:ℝ)^2 := by
  rw [Finset.sum_sub_distrib,total,total,← sub_div,← dotProduct_sub,div_le_iff₀ (by positivity)]
  linarith only [mixed_window hs hk hn ht]

theorem age_sum (f : ℕ → ℝ) (k : ℕ) :
    (∑ m ∈ Finset.range k, (m+1:ℝ)*f m) =
    ∑ j ∈ Finset.range k, ∑ i ∈ Finset.range (k-j), f (j+i) := by
  rw [← Finset.sum_range_diag_flip k (fun i j => f (i+j))]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h : (∑ i ∈ Finset.range (m+1), f (i+(m-i))) = ∑ _i ∈ Finset.range (m+1), f m := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  rw [h,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  push_cast
  rfl

theorem age_budget (hn : 256 ≤ n) (ht : k ≤ (n+3)^2) :
    (∑ m ∈ Finset.range k, (m+1:ℝ)*retMass 0 n m) ≤ 4001*(n+3:ℝ)^2 := by
  rw [age_sum (retMass 0 n) k]
  have h : (∑ j ∈ Finset.range k, ∑ i ∈ Finset.range k, retMass 0 n (j+i)) =
      visits 0 n k ⬝ᵥ visits 0 n k / (n+3:ℝ) := by
    simp only [visits,sum_dotProduct,dotProduct_sum,Escape.join,Finset.sum_div,retMass]
    rw [Finset.sum_comm]
  refine le_trans ?_ (h.trans_le ?_)
  · refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.sub_le _ _)) fun _ _ _ => ret_nn le_rfl _ _
  rw [div_le_iff₀ (by positivity)]
  linarith only [Escape.square_bound hn ht]

end
end Theory.KitaevPauli.Ring.Insertions
