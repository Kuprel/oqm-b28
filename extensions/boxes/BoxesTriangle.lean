import BoxesSupport

/-!
# Positivity from a constant path at a singleton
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

theorem constant_path (n k i j : ℕ) :
    let f := ways n k (point 0)
    cell f i j + cell (X*f) i j + cell (C X*f) i j ≤
      cell (ways n (k+1) (point 0)) i j := by
  have hp : (point (0:Fin (n+3))).1 1 ≠ 0 := by
    have he := succ_ne (show 2 ≤ n+3 by omega) 0
    rw [zero_add] at he
    change flip 0 (vac n) 1 ≠ 0
    rw [flip_other he]
    simp [vac]
  dsimp only
  unfold ways
  rw [build,cell_sum]
  apply le_trans _ (Finset.single_le_sum (f := fun z => cell (paint X (C X)
    ((point 0).1 z) ((point 0).1 (z+1)) (ways n k (point 0)) (ways n k (turn z (point 0)))) i j)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (1:Fin (n+3))))
  rw [paint,ite_eq_right hp,add_mul,add_mul,one_mul,add_cell,add_cell,add_cell]
  exact Nat.le_add_right _ _

theorem constant_pos (n : ℕ) (h : i+j ≤ k) : 0 < cell (ways n k (point 0)) i j := by
  induction k generalizing i j with
  | zero =>
    obtain ⟨rfl,rfl⟩ : i = 0 ∧ j = 0 := by omega
    simp [ways,build,cell]
  | succ k ih =>
    apply lt_of_lt_of_le _ (constant_path n k i j)
    rcases i with _|i
    · rcases j with _|j
      · exact lt_of_lt_of_le (ih (i := 0) (j := 0) (by omega))
          ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
      rw [cell_y]
      have e := ih (i := 0) (j := j) (by omega)
      omega
    rw [cell_x]
    have e := ih (i := i) (j := j) (by omega)
    omega

theorem inside (n : ℕ) (h : i+j ≤ k) : 0 < entry n k i j := by
  rw [entry,color,cell_sum]
  exact lt_of_lt_of_le (constant_pos n h)
    (Finset.single_le_sum (f := fun u => cell (ways n k u) i j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (point (0:Fin (n+3)))))

theorem support (n k i j : ℕ) : 0 < entry n k i j ↔ i+j ≤ k :=
  ⟨fun h => le_of_not_gt fun g => h.ne' (outside n g),inside n⟩

end
end Theory.KitaevPauli.Ring.Boxes
