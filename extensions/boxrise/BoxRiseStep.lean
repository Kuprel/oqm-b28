import BoxesOrder

/-!
# Splitting off the initial directed step
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.BoxRise
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Duo Filter Boxes PathGap
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a r s t p q K x y α β d ξ η : ℝ}
variable {u v : Config n} {T : Finset (Fin (n+3))}

open Polynomial

theorem swap (n k i j : ℕ) : entry n k i j = entry n k j i := by
  have ht : color n k = ∑ u : Config n, other n k u := by
    apply plug_ext
    intro a b _ _
    rw [color_plug,sumFree_swap]
    simp only [sumFree,free,map_sum,other,build_plug,plug_X,plug_CX,Nat.cast_one]
  unfold entry
  nth_rw 1 [ht]
  rw [cell_sum,show color n k = ∑ u : Config n, ways n k u from rfl,cell_sum]
  exact Finset.sum_congr rfl fun u _ => (ways_flip k u).symm _ _

def choices (u : Config n) : ℕ :=
  ∑ i : Fin (n+3), ((if u.1 i = 0 then 0 else 1) + (if u.1 (i+1) = 0 then 0 else 1))

theorem choices_le (u : Config n) : choices u ≤ 2*(n+3) := by
  rw [choices]
  apply le_trans (b := ∑ _i : Fin (n+3), 2)
  · exact Finset.sum_le_sum fun _ _ => by split_ifs <;> decide
  simp [mul_comm]

theorem one_reverse (u : Config n) :
    other n 1 u = ((n+3:ℕ):Two) * (1+C X) + (choices u:Two)*X := by
  rw [other,build,choices,Nat.cast_sum,Finset.sum_mul]
  have h : ((n+3:ℕ):Two) * (1+C X) = ∑ _i : Fin (n+3), (1+C X:Two) := by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have r := Equiv.sum_comp (Equiv.addRight (1 : Fin (n+3)))
    (fun i => if u.1 i = 0 then (C X : Two) else 0)
  change (∑ i, if u.1 (i+1) = 0 then (C X : Two) else 0) = _ at r
  apply add_right_cancel (b := ∑ i, if u.1 i = 0 then (C X : Two) else 0)
  rw [h,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  conv_rhs => rw [← r,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [paint,build,Nat.cast_one]
  split_ifs <;> push_cast <;> ring

def extra (n k : ℕ) : Two :=
  ∑ u : Config n, (choices u:Two) * ways n k u

theorem extend (n k : ℕ) :
    color n (k+1) = ((n+3:ℕ):Two)*(1+C X)*color n k + X*extra n k := by
  have h : color n (k+1) = ∑ u : Config n, other n 1 u * ways n k u := by
    apply plug_ext
    intro a b _ _
    simp only [color_plug,map_sum,map_mul,ways,other,build_plug,plug_X,plug_CX,Nat.cast_one]
    rw [sumFree,free,iterate]
    have e := forward_swap a b (fun _ : Config n => 1)
      (Duo.iterate a b (fun _ => 1) k)
    simpa only [dotProduct,one_mul,iterate] using e
  rw [h,show color n k = ∑ u : Config n, ways n k u from rfl,extra,
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun u _ => by rw [one_reverse]; ring

end
end Theory.KitaevPauli.Ring.BoxRise
