import ReturnInitial

/-!
# Counting only resets at empty sites
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Pascal
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y α β : ℝ}

open Polynomial

def update (b : Fin 2) (u v : ℕ[X]) : ℕ[X] :=
  if b = 0 then v else u + X*(u+v)

noncomputable def moves (w : Config n → ℕ) : ℕ → Config n → ℕ[X]
  | 0, u => C (w u)
  | k+1, u => ∑ i : Fin (n+3), update (u.1 i) (moves w k u) (moves w k (turn i u))

def free (n k : ℕ) := ∑ u : Config n, moves (fun _ => 1) k u
def pinned (n k : ℕ) := ∑ i, moves (targets n) k (point i)
def allCount (n k j : ℕ) := (free n k).coeff j
def ends (n k j : ℕ) := (pinned n k).coeff j

theorem moves_degree (w : Config n → ℕ) (k : ℕ) (x : Config n) :
    (moves w k x).natDegree ≤ k := by
  induction k generalizing x with
  | zero => simp [moves]
  | succ k ih =>
    rw [moves]
    apply natDegree_sum_le_of_forall_le
    intro i _
    rw [update]
    split
    · exact (ih _).trans (Nat.le_succ k)
    refine natDegree_add_le_of_degree_le ((ih _).trans (Nat.le_succ k)) ?_
    have hv := natDegree_add_le_of_degree_le (ih x) (ih (turn i x))
    exact natDegree_mul_le.trans (by rw [natDegree_X];omega)

theorem free_degree (n k : ℕ) : (free n k).natDegree ≤ k :=
  natDegree_sum_le_of_forall_le _ _ fun u _ => moves_degree _ _ u

theorem high (n : ℕ) (h : k < j) : allCount n k j = 0 :=
  coeff_eq_zero_of_natDegree_lt ((free_degree n k).trans_lt h)

theorem update_value (b : Fin 2) (u v : ℕ[X]) (hs : 0 ≤ s) :
    (1+s) * value (s/(1+s)) (update b u v) =
      idle s b * value (s/(1+s)) u + jump s b * value (s/(1+s)) v := by
  unfold value update idle jump
  split
  · ring
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_X,
    eval_add,eval_mul,eval_X]
  rw [mul_add,← mul_assoc (1+s) (s/(1+s)),mul_div_cancel₀ _ (by positivity : 1+s ≠ 0)]
  ring

theorem moves_value (hs : 0 ≤ s) (w : Config n → ℕ) (k : ℕ) (x : Config n) :
    (1+s)^k * value (s/(1+s)) (moves w k x) =
      ((kernel s n)^k *ᵥ fun x => (w x:ℝ)) x := by
  induction k generalizing x with
  | zero => simp [moves,value]
  | succ k ih =>
    rw [moves,value_sum,pow_succ,Finset.mul_sum,pow_succ' (kernel s n),
      ← mulVec_mulVec,kernel_row]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_assoc,update_value _ _ _ hs,← ih x,← ih (turn i x)]
    ring

end
end Theory.KitaevPauli.Ring.Pascal
