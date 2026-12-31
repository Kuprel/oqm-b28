import ReturnBalance

/-!
# A polynomial identity over the natural numbers

Both sides count paths. The second table uses the same moves and has
one occupied site at each end. The occupied sites may be different.
-/

set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace Theory.KitaevPauli.Ring.Returns
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

open Polynomial

def targets (n : ℕ) (u : Config n) : ℕ :=
  ∑ i : Fin (n+3), if point i = u then 1 else 0

noncomputable def visits (n : ℕ) : ℕ → Config n → ℕ[X]
  | 0, u => C (targets n u)
  | k+1, u => ∑ j : Fin (n+3), advance (u.1 j) (visits n k u) (visits n k (turn j u))

def returns (n k : ℕ) : ℕ[X] := ∑ i, visits n k (point i)

def ret (n k j : ℕ) := (returns n k).coeff j

theorem visits_degree (n k : ℕ) (w : Config n) : (visits n k w).natDegree ≤ k := by
  induction k generalizing w with
  | zero => simp [visits]
  | succ k ih =>
    rw [visits]
    exact natDegree_sum_le_of_forall_le _ _ fun j _ =>
      advance_degree (ih w) (ih (turn j w)) (w.1 j)

theorem ret_end (n : ℕ) (h : k < j) : ret n k j = 0 :=
  coeff_eq_zero_of_natDegree_lt ((natDegree_sum_le_of_forall_le _ _
    (fun i _ => visits_degree n k (point i))).trans_lt h)

theorem visits_value (s : ℝ) (n k : ℕ) (w : Config n) :
    value s (visits n k w) = fromOne s n k w := by
  unfold fromOne
  induction k generalizing w with
  | zero => simp [visits,targets,value,singles]
  | succ k ih =>
    rw [visits,value_sum,pow_succ',← mulVec_mulVec,kernel_row]
    exact Finset.sum_congr rfl fun j _ => by rw [advance_value,ih,ih]

theorem returns_value (s : ℝ) (n k : ℕ) :
    value s (returns n k) = back s n k := by
  rw [returns,value_sum]
  exact Finset.sum_congr rfl fun _ _ => visits_value _ _ _ _

theorem balance_poly (n k : ℕ) :
    C (n+3 : ℕ) * ((1+X)^2 * polynomial n k) =
    polynomial n (k+1) + C (2^(n+2) : ℕ) * (X^2 * returns n k) := by
  apply Polynomial.map_injective (Nat.castRingHom ℝ) (by
    intro a b hab
    exact Nat.cast_injective (R := ℝ) hab)
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Ici_infinite (0:ℝ)).mono
  intro s hs
  have h := balance hs n k
  rw [← polynomial_value,← polynomial_value,← returns_value,Survival.factor] at h
  have hcast (r : ℕ) : (Nat.castRingHom ℝ) r = (r:ℝ) := rfl
  simp only [mem_ofPred_eq,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,
    Polynomial.map_X,Polynomial.map_one,Polynomial.map_C,eval_mul,eval_add,eval_pow,
    eval_C,eval_one,eval_X,hcast]
  simpa only [value,Nat.cast_pow,Nat.cast_ofNat,mul_assoc] using h

theorem coefficient_balance (n k j : ℕ) :
    (n+3) * (count n k (j+2) + 2*count n k (j+1) + count n k j) =
      count n (k+1) (j+2) + 2^(n+2)*ret n k j := by
  have h := congrArg (fun p : ℕ[X] => p.coeff (j+2)) (balance_poly n k)
  have he (p : ℕ[X]) : (1+X)^2*p = p + (X*p + X*p) + X^2*p := by ring
  rw [coeff_C_mul,he,coeff_add,coeff_add,coeff_add,coeff_X_mul,coeff_X_pow_mul,
    coeff_add,coeff_C_mul,coeff_X_pow_mul] at h
  simpa only [count,ret,two_mul] using h

end
end Theory.KitaevPauli.Ring.Returns
