import FirstHitOdds

/-! For one mark direction alone, each step has exactly the same number of choices. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.FirstHit
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Duo
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
open Polynomial

def axis : Two →+* Two := C.comp constantCoeff

theorem axis_coeff (p : Two) (j : ℕ) : cell (axis p) 0 j = cell p 0 j := by
  simp [axis,cell]

theorem axis_X : axis X = 0 := by simp [axis]
theorem axis_CX : axis (C X) = C X := by simp [axis]

theorem painted (f : Config n → Two) (u : Config n) :
    axis (∑ v, paint (C X) X (u.1 v) (u.1 (v+1)) (f u) (f (turn v u))) =
    (∑ v, if u.1 v = 0 then axis (f (turn v u)) else (1+C X)*axis (f u)) +
    (∑ v, if u.1 (v+1) = 0 then C X*axis (f (turn v u)) else 0) := by
  rw [map_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold paint
  split_ifs <;> simp only [map_add,map_one,map_mul,axis_X,axis_CX,add_zero,zero_mul]

theorem painted_le (f : Config n → Two) (p : Two) (u : Config n)
    (h : ∀ v, Contains p (axis (f v))) :
    Contains (axis (Duo.row n)*p)
      (axis (∑ v, paint (C X) X (u.1 v) (u.1 (v+1)) (f u) (f (turn v u)))) := by
  let a := fun v => if u.1 v = 0 then p else (1+C X)*p
  let b := fun v => if u.1 v = 0 then C X*p else 0
  have e : (∑ v, b (v+1)) = ∑ v, b v := Equiv.sum_comp (Equiv.addRight 1) b
  have he : axis (Duo.row n)*p = (∑ v, a v) + ∑ v, b (v+1) := by
    rw [e,← Finset.sum_add_distrib]
    have hu (v) : a v + b v = (1+C X)*p := by
      unfold a b
      split <;> ring
    simp only [hu,Duo.row,map_mul,map_add,map_one,map_natCast,axis_X,axis_CX,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  rw [he,painted]
  apply add_contains
  · apply sum_contains
    intro v
    unfold a
    split
    · exact h _
    · exact mul_contains _ (h _)
  · apply sum_contains
    intro v
    unfold b
    split
    · exact mul_contains _ (h _)
    · exact ⟨0,by simp⟩

theorem build_le (n k : ℕ) (u : Config n) :
    Contains (axis (Duo.row n)^k) (axis (build (C X) X (targets n) k u)) := by
  induction k generalizing u with
  | zero =>
    have h := targets_le u
    rw [build,map_natCast,pow_zero]
    rcases Nat.eq_zero_or_pos (targets n u) with a|a
    · exact ⟨1,by simp [a]⟩
    · exact ⟨0,by simp [show targets n u = 1 by omega]⟩
  | succ k ih =>
    rw [build,pow_succ']
    exact painted_le _ _ _ ih

theorem ends_axis (n k : ℕ) :
    Contains (((n+3:ℕ):Two)*axis (Duo.row n)^k) (axis (ends n k)) := by
  have h (i : Fin (n+3)) := build_le n k (point i)
  rw [ends,map_sum]
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_contains _ _ h

end
end Theory.KitaevPauli.Ring.FirstHit
