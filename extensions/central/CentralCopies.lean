import CentralExtra

/-!
# An exact binomial expansion for all the marked path counts
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Central
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Real PathGap
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

open Polynomial

theorem expansion (n k : ℕ) :
    polynomial n k = ∑ i ∈ Finset.range (k+1),
      C (extra n k i) * (X^i * (1+X)^(k-i)) := by
  apply Polynomial.map_injective (Nat.castRingHom ℝ) (by
    intro a b hab
    exact Nat.cast_injective (R := ℝ) hab)
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Ici_infinite (0:ℝ)).mono
  intro s hs
  change value s (polynomial n k) = _
  rw [expand_value hs,extra_value,Finset.mul_sum,Polynomial.map_sum,eval_finsetSum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hpow : (1+s)^k = (1+s)^(k-i) * (1+s)^i := by rw [← pow_add,Nat.sub_add_cancel hik]
  have hpos : 0 < 1+s := by linarith [show 0 ≤ s from hs]
  have hc (m : ℕ) : (Nat.castRingHom ℝ) m = (m:ℝ) := rfl
  simp only [Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_X,
    Polynomial.map_one,Polynomial.map_C,eval_mul,eval_add,eval_pow,eval_C,eval_one,eval_X,
    hc,div_pow,hpow]
  field_simp

theorem binomial_sum (n k j : ℕ) :
    count n k j = ∑ i ∈ Finset.range (k+1),
      extra n k i * (if i ≤ j then (k-i).choose (j-i) else 0) := by
  rw [count,expansion,finsetSum_coeff]
  simp only [coeff_C_mul,coeff_X_pow_mul',coeff_one_add_X_pow,Nat.cast_id]

theorem copy_le (n : ℕ) (hi : i ≤ j) (hj : j ≤ k) :
    extra n k i * (k-i).choose (j-i) ≤ count n k j := by
  rw [binomial_sum]
  have he := Finset.single_le_sum (f := fun l => extra n k l *
    (if l ≤ j then (k-l).choose (j-l) else 0)) (fun l _ => Nat.zero_le _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le (hi.trans hj)))
  rwa [ite_eq_left hi] at he

theorem extra_zero (n k : ℕ) : (n+3)^k ≤ extra n k 0 := by
  have h := (end_bounds n k).1
  rw [normalized,show parameter (1/2) = 0 by norm_num [parameter],add_zero,one_pow,div_one,
    le_div_iff₀ (by positivity),one_mul] at h
  change ((n+3:ℕ):ℝ)^k ≤ value 0 (polynomial n k) at h
  rw [expand_value le_rfl,add_zero,one_pow,one_mul,zero_div,value,← coeff_zero_eq_eval_zero,coeff_map] at h
  change ((n+3:ℕ):ℝ)^k ≤ (extra n k 0 : ℝ) at h
  exact_mod_cast h

theorem copies (n : ℕ) (hj : j ≤ k) :
    (n+3)^k * k.choose j ≤ count n k j := by
  have he := copy_le n (Nat.zero_le j) hj
  rw [Nat.sub_zero,Nat.sub_zero] at he
  exact (Nat.mul_le_mul_right _ (extra_zero n k)).trans he

end
end Theory.KitaevPauli.Ring.Central
