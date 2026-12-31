import VoterDerivative

/-!
# The first and last positions and the singleton endpoint term
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Voter
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Polynomial
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N d : ℕ} {a b r s t c p q K x y z ε α β : ℝ}

theorem last_tagged (n k : ℕ) :
    tagged n k 0 = C (n+3 : ℕ) * polynomial n k := by
  have hf (u : Config n) : direct (table n 0) u = C (n+3 : ℕ) := by
    simp [direct,table, nsmul_eq_mul]
  rw [tagged,joinWalk,polynomial,mul_comm,Finset.sum_mul]
  simp only [hf]

theorem step_one (n : ℕ) (u : Config n) :
    walkStep (table n 0) u = C (n+3 : ℕ) + X * markStep (table n 0) u := by
  have ha : C (n+3 : ℕ) = ∑ _ : Fin (n+3), (1:ℕ[X]) := by
    simp [nsmul_eq_mul]
  rw [ha,walkStep,markStep,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [advance,table]
  split <;> ring

theorem first_tagged (n k : ℕ) :
    polynomial n (k+1) =
      C (n+3 : ℕ) * ((1+X) * polynomial n k) + X * tagged n 0 k := by
  have h : joinWalk (table n k) (walkStep (table n 0)) =
      C (n+3 : ℕ) * polynomial n k + X * joinWalk (table n k) (markStep (table n 0)) := by
    rw [joinWalk,joinWalk,polynomial,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    rw [step_one]
    ring
  rw [step_table,paths_split,mark_pair,← tagged,← tagged,last_tagged] at h
  rw [h]
  ring

theorem first_balance (n k : ℕ) :
    polynomial n (k+1) =
      (1+X) * tagged n 0 k + C (2^(n+2) : ℕ) * (X * returns n k) := by
  have h := balance_poly n k
  apply mul_left_cancel₀ (X_ne_zero (R := ℕ))
  apply add_left_cancel (a := polynomial n (k+1))
  calc
    _ = (1+X)*polynomial n (k+1) := by ring
    _ = C (n+3 : ℕ) * ((1+X)^2 * polynomial n k) + X*((1+X)*tagged n 0 k) := by
      rw [first_tagged]
      ring
    _ = _ := by rw [h]; ring

end
end Theory.KitaevPauli.Ring.Voter
