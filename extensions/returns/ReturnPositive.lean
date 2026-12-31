import ReturnSlope

/-!
# Uniform strict bounds for the first three positive indices

These estimates hold at every path length on every physical ring.
-/

set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace Theory.KitaevPauli.Ring.Returns
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

theorem cost_estimates (n k : ℕ) :
    cost n k 1 ≤ 3*(k:ℝ)*allC n (k+1) 0 ∧
    (k:ℝ)*cost n k 0 ≤ cost n k 1 ∧
    (k:ℝ)*cost n k 1 ≤ 2*cost n k 2 + cost n k 1 := by
  let c := (2:ℝ)^(n+2)
  have hc : 0 ≤ c := by unfold c; positivity
  have h := estimates n k
  have hu : (ret n k 1:ℝ) ≤ 3*(k:ℝ)*((n+3:ℕ):ℝ)^(k+1) := by
    exact_mod_cast (show ret n k 1 ≤ 3*k*(n+3)^(k+1) from h.upper)
  have hl : (k:ℝ)*ret n k 0 ≤ (ret n k 1:ℝ) := by
    exact_mod_cast (show k*ret n k 0 ≤ ret n k 1 from h.lower)
  have hs : (k:ℝ)*ret n k 1 ≤ 2*(ret n k 2:ℝ)+ret n k 1 := by
    exact_mod_cast (show k*ret n k 1 ≤ 2*ret n k 2 + ret n k 1 from h.second)
  unfold cost allC
  rw [ordinary,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
  change c * _ ≤ _ * (c * _) ∧ _ * (c * _) ≤ c * _ ∧ _ * (c * _) ≤ _ * (c * _) + c * _
  refine ⟨?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left hu hc]
  · linarith only [mul_le_mul_of_nonneg_left hl hc]
  linarith only [mul_le_mul_of_nonneg_left hs hc]

theorem past_end (n : ℕ) (h : k < j) : excess n k j = 0 := by
  simp [excess,allC,count_zero n h,count_zero n (show k < j+1 by omega)]

theorem first_bound (n k : ℕ) : 2*allC n (k+1) 0 ≤ excess n (k+1) 1 := by
  induction k with
  | zero =>
    rw [excess_one,past_end n (by decide : 0 < 1),allC,ordinary,cost,ret_empty]
    push_cast
    exact le_of_eq (by ring)
  | succ k ih =>
    rw [excess_one,base_step]
    linarith only [mul_le_mul_of_nonneg_left ih (sites_pos n).le,cost_nonneg n (k+1) 0]

theorem second_bound (n k : ℕ) : 4*(k:ℝ)*allC n (k+1) 0 ≤ excess n (k+1) 2 := by
  induction k with
  | zero => rw [past_end n (by decide : 0+1 < 2)]; simp
  | succ k ih =>
    have h := (cost_estimates n (k+1)).2.1
    rw [excess_two,base_step]
    push_cast at h ⊢
    linarith only [h,cost_nonneg n (k+1) 1,
      mul_le_mul_of_nonneg_left ih (sites_pos n).le,
      mul_le_mul_of_nonneg_left (first_bound n k) (sites_pos n).le]

theorem excess_three_gain (n k : ℕ) :
    sites n * excess n (k+2) 3 + (5*(k:ℝ)+4)*allC n (k+3) 0 ≤ excess n (k+3) 3 := by
  have h := cost_estimates n (k+2)
  have e := excess_three n (k+2)
  have l := mul_le_mul_of_nonneg_left (first_bound n (k+1)) (sites_pos n).le
  have r := mul_le_mul_of_nonneg_left (second_bound n (k+1)) (sites_pos n).le
  have b := base_step n (k+2)
  have hu := h.1
  have hv := h.2.2
  push_cast at hu hv r e
  linarith only [l,r,e,hu,hv,b,congrArg (fun x => (k:ℝ)*x) b]

theorem third_bound (n k : ℕ) : 0 < excess n (k+3) 3 := by
  have he (m : ℕ) (h : 0 ≤ excess n (m+2) 3) : 0 < excess n (m+3) 3 := by
    have h1 := mul_nonneg (sites_pos n).le h
    have h2 := base_pos n (m+3)
    exact lt_of_lt_of_le (add_pos_of_nonneg_of_pos h1
      (mul_pos (by positivity : 0 < 5*(m:ℝ)+4) h2)) (excess_three_gain n m)
  induction k with
  | zero => exact he 0 (past_end n (by decide : 0+2 < 3)).symm.le
  | succ k ih => exact he (k+1) ih.le

end
end Theory.KitaevPauli.Ring.Returns
