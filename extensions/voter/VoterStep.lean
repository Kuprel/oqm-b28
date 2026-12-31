import ReturnStrict

/-!
# A directed voter step and its transpose inside the periodic walk
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Voter
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Polynomial
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N d : ℕ} {a b r s t c p q K x y z ε α β : ℝ}

abbrev Column (n : ℕ) := Config n → ℕ[X]

/-- Stay at an empty site. At an occupied site flip that site and its successor.
We index the site by its predecessor so that the same involution works for all moves. -/
def push (u : Config n) (v : Fin (n+3)) : Config n :=
  if u.1 (v+1) = 0 then turn v u else u

def direct (f : Column n) (u : Config n) : ℕ[X] :=
  ∑ v, f (push u v)

def reverseStep (f : Column n) (u : Config n) : ℕ[X] :=
  ∑ v : Fin (n+3), if u.1 (v+1) = 0 then 0 else f u + f (turn v u)

def markStep (f : Column n) (u : Config n) : ℕ[X] :=
  ∑ v : Fin (n+3), if u.1 v = 0 then f (turn v u) else f u + f u + f (turn v u)

def walkStep (f : Column n) (u : Config n) : ℕ[X] :=
  ∑ v : Fin (n+3), advance (u.1 v) (f u) (f (turn v u))

def joinWalk (f g : Column n) : ℕ[X] := ∑ u, f u * g u

theorem join_symm (f g : Column n) : joinWalk f g = joinWalk g f :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem step_table (n i : ℕ) :
    walkStep (table n i) = table n (i+1) := by
  funext u
  rw [table,walkStep]

theorem turn_change (v : Fin (n+3)) (u : Config n) :
    (turn v u).1 (v+1) = u.1 (v+1) + 1 := by
  have h1 : (1 : Fin (n+3)) ≠ 0 := by
    have e : (1 : Fin (n+3)).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    exact Fin.val_ne_zero_iff.mp (by omega)
  have h2 : v+1 ≠ v+1+1 := fun h => h1 (add_eq_left.mp h.symm)
  exact (flip_other h2 _).trans (flip_same _ _)

theorem rearrange (v : Fin (n+3)) (F : Config n → ℕ[X]) :
    (∑ u, F (turn v u)) = ∑ u, F u :=
  Equiv.sum_comp (Function.Involutive.toPerm (turn v) (turn_twice v)) F

theorem mark_split (f : Column n) (u : Config n) :
    markStep f u = direct f u + reverseStep f u := by
  let d (i : Fin (n+3)) := if u.1 i = 0 then 0 else f u + f u
  have rot : (∑ i, d (i+1)) = ∑ i, d i := Equiv.sum_comp (Equiv.addRight 1) d
  calc
    _ = (∑ i, d i) + ∑ i, f (turn i u) := by
      rw [markStep,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [d]
      split <;> simp
    _ = _ := by
      rw [← rot,direct,reverseStep,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [d,push]
      split <;> ring

end
end Theory.KitaevPauli.Ring.Voter
