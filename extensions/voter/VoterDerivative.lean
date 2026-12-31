import VoterTranspose

/-!
# Counting all possible choices of the distinguished position
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Voter
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Polynomial
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N d : ℕ} {a b r s t c p q K x y z ε α β : ℝ}

/-- A directed step after i free moves and before j free moves. -/
def tagged (n i j : ℕ) : ℕ[X] :=
  joinWalk (table n i) (direct (table n j))

/-- The length is k+1. The directed step is not a mark. -/
def ways (n k i j : ℕ) : ℕ :=
  (tagged n i (k-i)).coeff j

def diffTable (n k : ℕ) (u : Config n) : ℕ[X] :=
  derivative (table n k u)

theorem advance_diff (b : Fin 2) (p q : ℕ[X]) :
    derivative (advance b p q) =
      (if b = 0 then q else p + p + q) + advance b (derivative p) (derivative q) := by
  unfold advance
  split <;> simp [derivative_mul] <;> ring

theorem diff_step (n k : ℕ) (u : Config n) :
    diffTable n (k+1) u = markStep (table n k) u + walkStep (diffTable n k) u := by
  rw [diffTable,table,map_sum,markStep,walkStep,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => advance_diff _ _ _

theorem diff_join (n i j : ℕ) :
    joinWalk (table n i) (diffTable n (j+1)) =
      (tagged n i j + tagged n j i) + joinWalk (table n (i+1)) (diffTable n j) := by
  rw [tagged,tagged,← mark_pair,← step_table,← walk_symm]
  simp only [joinWalk,diff_step,mul_add,Finset.sum_add_distrib]

theorem diff_positions (n i j : ℕ) :
    joinWalk (table n i) (diffTable n j) =
      ∑ l ∈ Finset.range j, (tagged n (i+l) (j-1-l) + tagged n (j-1-l) (i+l)) := by
  induction j generalizing i with
  | zero => simp [joinWalk,diffTable,table]
  | succ j ih =>
    rw [diff_join,ih,Finset.sum_range_succ',add_comm, Nat.add_zero,Nat.sub_zero]
    refine congrArg (· + (tagged n i j + tagged n j i)) ?_
    apply Finset.sum_congr rfl
    intro l _
    rw [show i+1+l = i+(l+1) by omega,show j-1-l = j+1-1-(l+1) by omega]

theorem derivative_tagged (n k : ℕ) :
    derivative (polynomial n (k+1)) = 2 * ∑ i ∈ Finset.range (k+1), tagged n i (k-i) := by
  have h := diff_positions n 0 (k+1)
  have hh : derivative (polynomial n (k+1)) = joinWalk (table n 0) (diffTable n (k+1)) := by
    simp [polynomial,joinWalk,table,diffTable]
  rw [hh,h,Finset.sum_add_distrib,two_mul]
  simp only [zero_add,Nat.add_sub_cancel]
  refine congrArg ((∑ i ∈ Finset.range (k+1), tagged n i (k-i)) + ·) ?_
  rw [← Finset.sum_range_reflect (fun i => tagged n i (k-i)) (k+1)]
  apply Finset.sum_congr rfl
  intro i hi
  have hl := Finset.mem_range.mp hi
  rw [show k+1-1 = k by omega,show k-(k-i)=i by omega]

theorem derivative_ways (n k j : ℕ) :
    (j+1) * count n (k+1) (j+1) = 2 * ∑ i ∈ Finset.range (k+1), ways n k i j := by
  have h := congrArg (fun P : ℕ[X] => P.coeff j) (derivative_tagged n k)
  simp only [coeff_derivative, two_mul,coeff_add,finsetSum_coeff, Nat.cast_id] at h
  simpa only [count, ways, two_mul,mul_comm] using h

end
end Theory.KitaevPauli.Ring.Voter
