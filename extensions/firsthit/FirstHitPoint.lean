import DuoStrict

/-! Singleton paths with no excursions give a lower bound in both variables. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.FirstHit
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Duo
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
open Polynomial

def Contains (f g : Two) : Prop := ∃ h : Two, f = g + h

theorem add_contains {a b c d : Two} (h : Contains a b) (j : Contains c d) :
    Contains (a+c) (b+d) := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨v,rfl⟩ := j
  exact ⟨u+v, by ring⟩

theorem mul_contains (c : Two) {a b : Two} (h : Contains a b) :
    Contains (c*a) (c*b) := by
  obtain ⟨u,rfl⟩ := h
  exact ⟨c*u, mul_add _ _ _⟩

theorem sum_contains {ι : Type} [Fintype ι] (a b : ι → Two) (h : ∀ i, Contains (a i) (b i)) :
    Contains (∑ i, a i) (∑ i, b i) := by
  unfold Contains at h
  choose f hf using h
  exact ⟨∑ i, f i,by simp only [hf,Finset.sum_add_distrib]⟩

theorem contains_cell {a b : Two} (h : Contains a b) (i j : ℕ) :
    cell b i j ≤ cell a i j := by
  obtain ⟨u,rfl⟩ := h
  simp only [cell,coeff_add]
  omega

theorem step_right (v : Fin (n+3)) :
    turn v (point (v+1)) = point (v+1+1) := by
  apply Subtype.ext
  change flip (v+1+1) (flip (v+1) (flip (v+1) (vac n))) = _
  rw [flip_twice]
  rfl

theorem step_left (v : Fin (n+3)) :
    turn v (point (v+1+1)) = point (v+1) := by
  rw [← step_right,turn_twice]

theorem paint_lower (f : Config n → Two) (p : Two) (h : ∀ i, Contains (f (point i)) p)
    (i v : Fin (n+3)) :
    Contains (paint (C X) X ((point i).1 v) ((point i).1 (v+1)) (f (point i)) (f (turn v (point i))))
      ((if v = i then 0 else (1+C X+X)*p) +
       ((if v+1 = i then C X*p else 0) + (if v+1+1 = i then X*p else 0))) := by
  unfold paint
  apply add_contains
  · by_cases he : v = i
    · rw [ite_eq_left he]
      exact ⟨_,(zero_add _).symm⟩
    · have hu : (point i).1 v ≠ 0 := by
        change flip i (vac n) v ≠ 0
        rw [flip_other he]
        exact one_ne_zero
      rw [ite_eq_right hu,ite_eq_right he]
      exact mul_contains _ (h i)
  · have hd : v+1+1 ≠ v+1 := fun e => one_ne_zero (add_eq_left.mp e)
    by_cases he : v+1 = i
    · subst i
      have hu : (point (v+1)).1 (v+1) = 0 := by simp [point,flip,vac]
      rw [ite_eq_left hu,ite_eq_left rfl,ite_eq_right hd,add_zero,step_right]
      exact mul_contains _ (h _)
    · have hu : (point i).1 (v+1) ≠ 0 := by
        change flip i (vac n) (v+1) ≠ 0
        rw [flip_other he]
        exact one_ne_zero
      rw [ite_eq_right hu,ite_eq_right he,zero_add]
      by_cases ha : v+1+1 = i
      · subst i
        rw [ite_eq_left rfl,step_left]
        exact mul_contains _ (h _)
      · rw [ite_eq_right ha]
        exact ⟨_,(zero_add _).symm⟩

end
end Theory.KitaevPauli.Ring.FirstHit
