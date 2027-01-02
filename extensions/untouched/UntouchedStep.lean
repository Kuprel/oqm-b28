import UntouchedCharacter

/-! The three moves send a spin product to a sum of spin products. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.Untouched
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Duo FirstHit
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
open Polynomial

def readout (s : Mask n) (f : Config n → ℝ) := ∑ u, phase s u * f u

def plain (v : Site n) (f : Config n → ℝ) (u : Config n) :=
  if u.1 v = 0 then f (turn v u) else f u

def along (v : Site n) (f : Config n → ℝ) (u : Config n) :=
  if u.1 (v+1) = 0 then f (turn v u) else f u

def against (v : Site n) (f : Config n → ℝ) (u : Config n) :=
  if u.1 (v+1) = 0 then 0 else f u + f (turn v u)

theorem turn_bit (v : Site n) (u : Config n) :
    (turn v u).1 (v+1) = u.1 (v+1) + 1 := by
  have h : v+1 ≠ v+1+1 := fun e => one_ne_zero (add_eq_left.mp e.symm)
  exact (flip_other h _).trans (flip_same _ _)

theorem swap_sum (v : Site n) (f : Config n → ℝ) :
    (∑ u, f (turn v u)) = ∑ u, f u :=
  Equiv.sum_comp (Function.Involutive.toPerm (turn v) (turn_twice v)) f

theorem straight (s : Mask n) (v : Site n) (f : Config n → ℝ) :
    readout s (plain v f) =
      ∑ u, (if u.1 v = 0 then phase s (turn v u) else phase s u) * f u := by
  let a := fun u : Config n => if u.1 v = 0 then phase s u*f (turn v u) else 0
  let b := fun u : Config n => if u.1 v = 0 then 0 else phase s u*f u
  calc
    _ = (∑ u, a u) + ∑ u, b u := by
      rw [readout,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      unfold plain a b
      split <;> simp
    _ = _ := by
      rw [← swap_sum v a,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [a,b,turn_twice,turn_same]
      split <;> simp

theorem forward (s : Mask n) (v : Site n) (f : Config n → ℝ) :
    readout s (along v f) =
      ∑ u, (if u.1 (v+1) = 0 then 0 else phase s u + phase s (turn v u)) * f u := by
  let a := fun u : Config n => if u.1 (v+1) = 0 then phase s u*f (turn v u) else 0
  let b := fun u : Config n => if u.1 (v+1) = 0 then 0 else phase s u*f u
  calc
    _ = (∑ u, a u) + ∑ u, b u := by
      rw [readout,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      unfold along a b
      split <;> simp
    _ = _ := by
      rw [← swap_sum v a,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [a,b,turn_twice,turn_bit]
      generalize u.1 (v+1) = d
      fin_cases d <;> norm_num
      ring

theorem backward (s : Mask n) (v : Site n) (f : Config n → ℝ) :
    readout s (against v f) =
      ∑ u, (if u.1 (v+1) = 0 then phase s (turn v u) else phase s u) * f u := by
  let a := fun u : Config n => if u.1 (v+1) = 0 then 0 else phase s u*f (turn v u)
  let b := fun u : Config n => if u.1 (v+1) = 0 then 0 else phase s u*f u
  calc
    _ = (∑ u, a u) + ∑ u, b u := by
      rw [readout,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      unfold against a b
      split <;> ring
    _ = _ := by
      rw [← swap_sum v a,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [a,b,turn_twice,turn_bit]
      generalize u.1 (v+1) = d
      fin_cases d <;> norm_num

end
end Theory.KitaevPauli.Ring.Untouched
