import ShadeReplace

/-!
# Every fixed mark count is positive in both bases
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Shade
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open Polynomial

def atMark (u : Colors n) (i : ℕ) : Vec n := fun x => ((u x).coeff i : ℝ)
def part (n k i : ℕ) := atMark (half n k) i

theorem atMark_times (M : Count n) (u : Colors n) (i : ℕ) :
    atMark (times M u) i = realOf M *ᵥ atMark u i := by
  funext x
  simp only [atMark,times,finsetSum_coeff,coeff_C_mul,Nat.cast_sum,Nat.cast_mul]
  rfl

theorem atMark_j (u : Colors n) (i : ℕ) :
    atMark (times (both n) u) i = J n *ᵥ atMark u i := by
  have he : realOf (both n) = J n := by ext x y;exact both_eq _ _
  rw [atMark_times,he]

theorem part_start (n : ℕ) : part n 0 0 = free n := by
  funext x
  simp [part,atMark,half,free]

theorem part_high (h : k < i) : part n k i = 0 := by
  funext x
  simp [part,atMark,natDegree_le_iff_coeff_eq_zero.mp (half_degree n k x) i h]

theorem part_null (n k : ℕ) : part n (k+1) 0 = idle n *ᵥ part n k 0 := by
  unfold part idle
  rw [← atMark_times]
  funext x
  simp only [atMark,half,coeff_add,coeff_X_mul_zero,add_zero]

theorem part_next (n k i : ℕ) :
    part n (k+1) (i+1) = idle n *ᵥ part n k (i+1) + paint n *ᵥ part n k i := by
  unfold part idle paint
  rw [← atMark_times,← atMark_times]
  funext x
  simp only [atMark,half,coeff_add,coeff_X_mul,Nat.cast_add,Pi.add_apply]

theorem part_cone (n k i : ℕ) : Cone (part n k i) := by
  induction k generalizing i with
  | zero =>
    cases i with
    | zero => rw [part_start];exact free_cone _
    | succ i => rw [part_high (Nat.succ_pos i)];exact zero_cone _
  | succ k ih =>
    cases i with
    | zero => rw [part_null];exact (ih 0).stay
    | succ i => rw [part_next];exact (ih _).stay.add (ih _).mark

end
end Theory.KitaevCut.Shade
