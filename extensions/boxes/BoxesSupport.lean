import DuoTest

/-!
# The exact support of the two counts
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Boxes
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Duo Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a r s t p q K x y α β d ξ η : ℝ}
variable {u v : Config n} {T : Finset (Fin (n+3))}

open Polynomial

theorem add_cell (f g : Two) (i j : ℕ) :
    cell (f+g) i j = cell f i j + cell g i j := by rw [cell,cell,cell,coeff_add,coeff_add]

theorem cell_sum {ι : Type} (s : Finset ι) (f : ι → Two) (i j : ℕ) :
    cell (∑ u ∈ s, f u) i j = ∑ u ∈ s, cell (f u) i j := by
  simp only [cell,finsetSum_coeff]

theorem cell_x (f : Two) (i j : ℕ) : cell (X*f) (i+1) j = cell f i j := by
  rw [cell,cell,coeff_X_mul]

theorem cell_y (f : Two) (i j : ℕ) : cell (C X*f) i (j+1) = cell f i j := by
  rw [cell,cell,coeff_C_mul,coeff_X_mul]

def Short (k : ℕ) (f : Two) : Prop := ∀ i j, k < i+j → cell f i j = 0

theorem Short.add {f g : Two} (hf : Short k f) (hg : Short k g) : Short k (f+g) := by
  intro i j he
  rw [add_cell,hf i j he,hg i j he]

theorem Short.next {f : Two} (hf : Short k f) : Short (k+1) f :=
  fun i j h => hf i j (by omega)

theorem Short.left {f : Two} (hf : Short k f) : Short (k+1) (X*f) := by
  intro i j h
  obtain _|i := i
  · rw [cell,coeff_X_mul_zero,coeff_zero]
  rw [cell_x,hf i j (by omega)]

theorem Short.right {f : Two} (hf : Short k f) : Short (k+1) (C X*f) := by
  intro i j h
  obtain _|j := j
  · rw [cell,coeff_C_mul,coeff_X_mul_zero]
  rw [cell_y,hf i j (by omega)]

theorem Short.local {f g : Two} (hf : Short k f) (hg : Short k g) (u v : Fin 2) :
    Short (k+1) (paint X (C X) u v f g) := by
  unfold paint
  apply Short.add
  · split
    · exact hg.next
    rw [add_mul,add_mul,one_mul]
    exact (hf.next.add hf.left).add hf.right
  split
  · exact hg.left
  exact hg.right

def ways (n k : ℕ) := build X (C X) (fun _ : Config n => 1) k

theorem ways_short (k : ℕ) (u : Config n) : Short k (ways n k u) := by
  unfold ways
  induction k generalizing u with
  | zero =>
    intro i j h
    obtain _|i := i
    · have hj : j ≠ 0 := by omega
      simp [cell,build,coeff_one,hj]
    simp [cell,build,coeff_one]
  | succ k ih =>
    intro i j h
    rw [build,cell_sum]
    exact Finset.sum_eq_zero fun w _ => ((ih u).local (ih (turn w u)) _ _) i j h

theorem outside (n : ℕ) (h : k < i+j) : entry n k i j = 0 := by
  rw [entry,color,cell_sum]
  exact Finset.sum_eq_zero fun w _ => ways_short k w i j h

end
end Theory.KitaevPauli.Ring.Boxes
