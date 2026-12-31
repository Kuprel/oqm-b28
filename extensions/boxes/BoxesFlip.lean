import BoxesPair

/-!
# Swapping the weights on the two halves of a path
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

def Flips (f g : Two) := ∀ i j, cell f i j = cell g j i
def other (n k : ℕ) := build (C X) X (fun _ : Config n => 1) k

theorem Flips.add {f g a b : Two} (hf : Flips f g) (ha : Flips a b) :
    Flips (f+a) (g+b) := fun i j => by rw [add_cell,add_cell,hf i j,ha i j]

theorem Flips.symm {f g : Two} (h : Flips f g) : Flips g f :=
  fun i j => (h j i).symm

theorem Flips.left {f g : Two} (h : Flips f g) : Flips (X*f) (C X*g) := by
  intro i j
  obtain _|i := i
  · rw [cell,cell,coeff_X_mul_zero,coeff_zero,coeff_C_mul,coeff_X_mul_zero]
  rw [cell_x,cell_y,h i j]

theorem Flips.right {f g : Two} (h : Flips f g) : Flips (C X*f) (X*g) :=
  h.symm.left.symm

theorem Flips.paint {f g a b : Two} (hf : Flips f g) (ha : Flips a b) (u v : Fin 2) :
    Flips (Duo.paint X (C X) u v f a) (Duo.paint (C X) X u v g b) := by
  unfold Duo.paint
  apply Flips.add
  · split
    · exact ha
    simp only [add_mul,one_mul]
    exact (hf.add hf.left).add hf.right
  split
  · exact ha.left
  exact ha.right

theorem ways_flip (k : ℕ) (u : Config n) : Flips (ways n k u) (other n k u) := by
  induction k generalizing u with
  | zero =>
    intro i j
    obtain _|i := i <;> obtain _|j := j <;> simp [ways,other,build,cell,coeff_one]
  | succ k ih =>
    intro i j
    rw [ways,other,build,build,cell_sum,cell_sum]
    exact Finset.sum_congr rfl fun v _ => ((ih u).paint (ih (turn v u)) _ _) i j

theorem iter_add (x y : ℝ) (w : Config n → ℝ) (k l : ℕ) :
    Duo.iterate x y w (k+l) = Duo.iterate x y (Duo.iterate x y w l) k := by
  induction k with
  | zero => rw [zero_add,Duo.iterate]
  | succ k ih => rw [Nat.succ_add,Duo.iterate,ih,Duo.iterate]

theorem split_colors (n k : ℕ) :
    color n (2*k) = ∑ u, ways n k u * other n k u := by
  apply plug_ext
  intro x y _ _
  simp only [color_plug,map_sum,map_mul,ways,other,build_plug,plug_X,plug_CX,Nat.cast_one]
  rw [sumFree,free,two_mul,iter_add]
  have e := iter_swap x y (fun _ : Config n => 1)
    (Duo.iterate x y (fun _ => 1) k) k
  simpa only [dotProduct,one_mul] using e.trans
    (dotProduct_comm _ _)

end
end Theory.KitaevPauli.Ring.Boxes
