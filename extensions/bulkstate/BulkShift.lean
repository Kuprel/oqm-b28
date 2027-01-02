import BulkLimit

/-! Translation invariance follows by losing one end term in a long chain. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Theory.KitaevBlock.Bulk
open Matrix ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev KitaevBound KitaevLimit
open Qubit (σx σy σz)
open Surface _root_.Theory.KitaevBlock.Tilt Set Filter KitaevPauli
open scoped ComplexOrder Topology MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {n m d i : ℕ} {α t : ℝ}
theorem back_read (α : ℝ) (X : Register (n+1)) {w : ℕ} (hw : n+1 ≤ w) :
    |reading α X w - reading α (back X 1) w| ≤ (‖X + Xᴴ‖/2)/((w:ℝ)+1) := by
  have k : n ≤ w := by omega
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hw
  let p := (finite α (n+1+d)).eval
  have u : (∑ i ∈ Finset.range (d+1), p (slot (back X 1) (n+1+d) i)) =
      ∑ i ∈ Finset.range (d+1), p (slot X (n+1+d) i) :=
    Finset.sum_congr rfl fun i hi => congrArg p (slot_back X d
      (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
  unfold p at u
  unfold reading
  rw [show n+1+d-n = d+1 by omega,Nat.add_sub_cancel_left,u,
    Finset.sum_range_succ _ (d+1),← sub_div,add_sub_cancel_left,abs_div,
    abs_of_pos (show 0 < ((n+1+d:ℕ):ℝ)+1 by positivity)]
  exact div_le_div_of_nonneg_right (slot_bound α X k _) (by positivity)

theorem front_read (α : ℝ) (X : Register (n+1)) {w : ℕ} (hw : n+1 ≤ w) :
    |reading α X w - reading α (front 1 X) w| ≤ (‖X + Xᴴ‖/2)/((w:ℝ)+1) := by
  have k : n ≤ w := by omega
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hw
  let p := (finite α (n+1+d)).eval
  have u : (∑ i ∈ Finset.range (d+1), p (slot (front 1 X) (n+1+d) i)) =
      ∑ i ∈ Finset.range (d+1), p (slot X (n+1+d) (i+1)) :=
    Finset.sum_congr rfl fun i hi => congrArg p (slot_front X d
      (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
  unfold p at u
  unfold reading
  rw [show n+1+d-n = d+1 by omega,Nat.add_sub_cancel_left,u,
    Finset.sum_range_succ' _ (d+1),← sub_div,add_sub_cancel_left,abs_div,
    abs_of_pos (show 0 < ((n+1+d:ℕ):ℝ)+1 by positivity)]
  exact div_le_div_of_nonneg_right (slot_bound α X k _) (by positivity)

theorem mean_back (α : ℝ) (X : Register (n+1)) :
    mean α (back X 1) = mean α X := by
  have h := le_of_tendsto_of_tendsto
    ((towards_mean α X).sub (towards_mean α (back X 1))).abs (small_ratio (‖X+Xᴴ‖/2))
    ((large (n+1)).mono fun _ k => back_read α X k)
  exact (sub_eq_zero.mp (abs_nonpos_iff.mp h)).symm

theorem mean_front (α : ℝ) (X : Register (n+1)) :
    mean α (front 1 X) = mean α X := by
  have h := le_of_tendsto_of_tendsto
    ((towards_mean α X).sub (towards_mean α (front 1 X))).abs (small_ratio (‖X+Xᴴ‖/2))
    ((large (n+1)).mono fun _ k => front_read α X k)
  exact (sub_eq_zero.mp (abs_nonpos_iff.mp h)).symm

theorem mean_move (α : ℝ) (X : Register (n+1)) (d i : ℕ) :
    mean α (move 1 X d i) = mean α X := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih => cases i with
    | zero => exact (mean_back α (move 1 X d 0)).trans (ih 0)
    | succ i => exact (mean_front α (move 1 X d i)).trans (ih i)

theorem mean_inside (α : ℝ) (X : Register (n+1)) :
    mean α (inside X) = mean α X := by rw [inside,mean_front,mean_back]

theorem mean_shift (α : ℝ) {X Y : Register (n+2)} (h : Move X Y) :
    mean α X = mean α Y := by
  obtain ⟨W,_,hw⟩ := h
  have v := congrArg (mean α) hw
  simp only [map_sub,mean_back,mean_front,sub_self] at v
  exact sub_eq_zero.mp v

end
end Theory.KitaevBlock.Bulk
