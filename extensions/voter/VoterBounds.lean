import VoterCriterion

/-!
# Injecting each tagged family into the ordinary count with an additional mark
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Voter
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Polynomial
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N d : ℕ} {a b r s t c p q K x y z ε α β : ℝ}

def plainStep (f : Column n) (u : Config n) : ℕ[X] :=
  ∑ v : Fin (n+3), if u.1 v = 0 then f (turn v u) else f u

theorem decompose (f : Column n) (u : Config n) :
    walkStep f u = plainStep f u + X * markStep f u := by
  rw [walkStep,plainStep,markStep,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  simp only [advance]
  split <;> ring

theorem path_insertion (n i j : ℕ) :
    polynomial n (i+(j+1)) =
      joinWalk (table n i) (plainStep (table n j)) +
        X * (tagged n i j + tagged n j i) := by
  rw [← paths_split,← step_table,tagged,tagged,← mark_pair]
  simp only [joinWalk,decompose,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  ring

theorem ways_pair_bound (n k j : ℕ) (hi : i ≤ k) :
    ways n k i j + ways n k (k-i) j ≤ count n (k+1) (j+1) := by
  have h := path_insertion n i (k-i)
  rw [show i+(k-i+1) = k+1 by omega] at h
  rw [count,h,coeff_add,coeff_X_mul,coeff_add,ways,ways,show k-(k-i) = i by omega]
  exact Nat.le_add_left _ _

theorem ways_bound (n k j : ℕ) (hi : i ≤ k) :
    ways n k i j ≤ count n (k+1) (j+1) :=
  (Nat.le_add_right _ _).trans (ways_pair_bound n k j hi)

theorem pair_cap (n k j : ℕ) (hi : i ≤ k) :
    pairWays n k i j ≤ count n (k+1) (j+2) + count n (k+1) (j+1) :=
  Nat.add_le_add (ways_bound n k (j+1) hi) (ways_bound n k j hi)

theorem first_cap (n k j : ℕ) :
    pairWays n k 0 j ≤ count n (k+1) (j+1) := by
  rw [first_ways]
  exact Nat.le_add_right _ _

theorem constant_ways (n k : ℕ) (hi : i ≤ k) :
    ways n k i 0 = count n (k+1) 0 := by
  have hf (j : ℕ) (u : Config n) : (table n j u).coeff 0 = (n+3)^j := by
    induction j generalizing u with
    | zero => simp [table]
    | succ a ih =>
      have hm (v : Fin (n+3)) :
          (advance (u.1 v) (table n a u) (table n a (turn v u))).coeff 0 = (n+3)^a := by
        unfold advance
        split <;> simp [ih]
      rw [table,finsetSum_coeff]
      simp only [hm,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,pow_succ']
  rw [ways,tagged,joinWalk,finsetSum_coeff,ordinary]
  simp only [direct,mul_coeff_zero,finsetSum_coeff,hf,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,states,nsmul_eq_mul,Nat.cast_id]
  rw [← mul_assoc ((n+3)^i),← pow_succ,← pow_add,show i+1+(k-i) = k+1 by omega]

end
end Theory.KitaevPauli.Ring.Voter
