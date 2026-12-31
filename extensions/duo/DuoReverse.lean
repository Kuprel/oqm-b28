import DuoIdentity

/-!
# Time reversal and the binomial axes
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Duo
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a r s t p q K x y α β d ξ η : ℝ}
variable {u v : Config n} {T : Finset (Fin (n+3))}

theorem current_swap (v w : Config n → ℝ) :
    v ⬝ᵥ current w = -(current v ⬝ᵥ w) := by
  simp only [dotProduct,current,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm,Finset.sum_comm (s := Finset.univ (α := Config n)),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp (Function.Involutive.toPerm (turn i) (turn_twice i))
    (fun u => v u * (z (u.1 (i+1)) * w (turn i u))),← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro u _
  change v (turn i u) * (z ((turn i u).1 (i+1)) * w (turn i (turn i u))) = _
  have step : (turn i u).1 (i+1) = u.1 (i+1) + 1 := by
    have h1 : (1 : Fin (n+3)) ≠ 0 := by
      have e : (1 : Fin (n+3)).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
      exact Fin.val_ne_zero_iff.mp (by omega)
    have h2 : i+1 ≠ i+1+1 := fun h => h1 (add_eq_left.mp h.symm)
    exact (flip_other h2 _).trans (flip_same _ _)
  rw [turn_twice,step]
  generalize u.1 (i+1) = d
  fin_cases d <;> norm_num [z]

theorem forward_swap (x y : ℝ) (v w : Config n → ℝ) :
    v ⬝ᵥ forward x y w = forward y x v ⬝ᵥ w := by
  rw [forward,forward,dotProduct_add,add_dotProduct,dotProduct_smul,smul_dotProduct,
    current_swap,smul_eq_mul,smul_eq_mul,add_comm y x,dotProduct_mulVec,
    ← mulVec_transpose,kernel_symm]
  ring

theorem iter_swap (x y : ℝ) (v w : Config n → ℝ) (k : ℕ) :
    v ⬝ᵥ iterate x y w k = iterate y x v k ⬝ᵥ w := by
  have ht (v : Config n → ℝ) (l : ℕ) : iterate y x (forward y x v) l = forward y x (iterate y x v l) := by
    induction l with
    | zero => rw [iterate,iterate]
    | succ l ih => rw [iterate,ih,iterate]
  induction k generalizing v with
  | zero => rw [iterate,iterate]
  | succ k ih =>
    rw [iterate,forward_swap,ih,iterate,ht]

theorem sumFree_swap (x y : ℝ) (n k : ℕ) :
    sumFree x y n k = sumFree y x n k := by
  simpa only [sumFree,free,dotProduct,one_mul,mul_one] using
    iter_swap x y (fun _ : Config n => 1) (fun _ => 1) k

theorem free_axis (x : ℝ) (hx : 0 ≤ x) (n k : ℕ) :
    sumFree x 0 n k = (normal x 0 n)^k * 2^(n+2) := by
  induction k with
  | zero => simp [sumFree,free,iterate,states]
  | succ k ih =>
    have h := two_balance hx le_rfl n k
    rw [ih,mul_zero,zero_mul,mul_zero,add_zero] at h
    rw [← h,pow_succ' (normal x 0 n),mul_assoc]

end
end Theory.KitaevPauli.Ring.Duo
