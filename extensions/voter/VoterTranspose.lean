import VoterStep

/-!
# Reversing a path through a specified step
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Voter
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Polynomial
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N d : ℕ} {a b r s t c p q K x y z ε α β : ℝ}

theorem tilt_pair (v : Fin (n+3)) (f g : Column n) :
    (∑ u, f u * g (push u v)) =
    ∑ u, (if u.1 (v+1) = 0 then 0 else f u + f (turn v u)) * g u := by
  let F (u : Config n) := if u.1 (v+1) = 0 then f u * g (turn v u) else 0
  let G (u : Config n) := if u.1 (v+1) = 0 then 0 else f u * g u
  calc
    _ = (∑ u, F u) + ∑ u, G u := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro u _
      simp only [push,F,G]
      split <;> simp
    _ = _ := by
      rw [← rearrange v F,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro u _
      simp only [F,G,turn_twice,turn_change]
      generalize u.1 (v+1) = b
      fin_cases b <;> norm_num
      ring

theorem tilt_symm (f g : Column n) :
    joinWalk f (direct g) = joinWalk (reverseStep f) g := by
  simp only [joinWalk,direct,reverseStep,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm,Finset.sum_comm (s := Finset.univ (α := Config n))]
  exact Finset.sum_congr rfl fun v _ => tilt_pair v f g

theorem walk_pair (v : Fin (n+3)) (f g : Column n) :
    (∑ u, f u * advance (u.1 v) (g u) (g (turn v u))) =
    ∑ u, advance (u.1 v) (f u) (f (turn v u)) * g u := by
  let F (u : Config n) := f u * advance (u.1 v) 0 (g (turn v u))
  let G (u : Config n) := f u * advance (u.1 v) (g u) 0
  calc
    _ = (∑ u, F u) + ∑ u, G u := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro u _
      simp only [F,G,advance]
      split <;> ring
    _ = _ := by
      rw [← rearrange v F,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro u _
      simp only [F,G,turn_twice,turn_same,advance]
      split <;> ring

theorem walk_symm (f g : Column n) :
    joinWalk f (walkStep g) = joinWalk (walkStep f) g := by
  simp only [joinWalk,walkStep,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm,Finset.sum_comm (s := Finset.univ (α := Config n))]
  exact Finset.sum_congr rfl fun v _ => walk_pair v f g

theorem mark_pair (f g : Column n) :
    joinWalk f (markStep g) = joinWalk f (direct g) + joinWalk g (direct f) := by
  rw [tilt_symm g f,join_symm (reverseStep g)]
  simp only [joinWalk,mark_split,mul_add,Finset.sum_add_distrib]

theorem paths_split (n i j : ℕ) :
    joinWalk (table n i) (table n j) = polynomial n (i+j) := by
  induction i generalizing j with
  | zero => simp [joinWalk,table,polynomial]
  | succ i ih =>
    rw [← step_table,← walk_symm,step_table,ih,Nat.succ_add,Nat.add_succ]

end
end Theory.KitaevPauli.Ring.Voter
