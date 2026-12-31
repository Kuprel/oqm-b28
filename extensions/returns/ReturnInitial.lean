import ReturnCounts

/-!
# Exact counts with no marks or one mark

The normalization of the duality fixes the number of starting states.
-/

set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace Theory.KitaevPauli.Ring.Returns
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

open Polynomial

theorem point_injective (n : ℕ) : Function.Injective (point (n := n)) := by
  intro i j h
  by_contra hn
  have he : flip i (vac n) i = flip j (vac n) i :=
    congrArg (fun u : Config n => u.1 i) h
  rw [flip_other hn] at he
  simp [flip,vac] at he

theorem targets_point (i : Fin (n+3)) : targets n (point i) = 1 := by
  simp [targets,(point_injective n).eq_iff]

theorem targets_le (u : Config n) : targets n u ≤ 1 := by
  by_cases h : ∃ i, point i = u
  · obtain ⟨i,rfl⟩ := h
    exact le_of_eq (targets_point i)
  push Not at h
  simp [targets,h]

theorem ret_empty (n : ℕ) : ret n 0 0 = n+3 := by
  simp [ret,returns,visits,targets_point]

theorem states (n : ℕ) : Fintype.card (Config n) = 2^(n+2) := by
  have h := dual_total (n := n) (fun _ => 1)
  rw [← vacuum_dual,mulVec_mulVec,dual_square,smul_mulVec,one_mulVec,
    Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one] at h
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at h
  exact_mod_cast (show ((Fintype.card (Config n) : ℝ) : ℂ) = (2:ℂ)^(n+2) from h.symm)

theorem count_next (n k : ℕ) :
    count n (k+1) 0 = (n+3)*count n k 0 ∧
    count n (k+1) 1 = (n+3)*(count n k 1 + 2*count n k 0) := by
  have h (i : ℕ) := congrArg (fun p : ℕ[X] => p.coeff i) (balance_poly n k)
  have he (p : ℕ[X]) : (1+X)^2*p = p + (X*p + X*p) + X^2*p := by ring
  constructor
  · simpa [count,he,coeff_X_pow_mul'] using (h 0).symm
  have h1 := (h 1).symm
  rw [coeff_add,coeff_C_mul,he,coeff_C_mul,coeff_add,coeff_add,coeff_add,
    coeff_X_mul (polynomial n k) 0] at h1
  simpa [count,coeff_X_pow_mul',two_mul] using h1

theorem ordinary (n k : ℕ) : count n k 0 = 2^(n+2)*(n+3)^k := by
  induction k with
  | zero => rw [count,polynomial,finsetSum_coeff]; simp [table,states]
  | succ k ih => rw [(count_next n k).1,ih,pow_succ]; ring

theorem first (n k : ℕ) : count n k 1 = 2*k*count n k 0 := by
  induction k with
  | zero => simp [count_zero n]
  | succ k ih => rw [(count_next n k).2,(count_next n k).1,ih]; ring

theorem ordinary_pos (n k : ℕ) : 0 < count n k 0 := by
  rw [ordinary]
  positivity

end
end Theory.KitaevPauli.Ring.Returns
