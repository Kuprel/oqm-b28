import InsetWaveMarks

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6200
set_option exponentiation.threshold 1024
namespace Theory.KitaevCut.Inset.Machine.Iron.Rotor
open Matrix Guard StrictRun Coef Ends
noncomputable section


variable {a : Rotor} {n : ℕ}

theorem Visible.extra (h : a.Visible n) (hl : a.left = true) (i : Fin n) :
    a.E n (.inr i) = (a.s.basis n).col true i := by
  funext w
  induction w using List.reverseRecOn generalizing i with
  | nil =>
    rw [E_nil,add_index,start,base_nil]
    have hi : 88 + i.val ≥ 88 := by omega
    simp [show ¬88 + i.val < 83 by omega,show 88+i.val ≠ 84 by omega,
      show 88+i.val ≠ 87 by omega,show ¬88+i.val < 88 by omega]
  | append_singleton w d ih =>
    rw [← show grow a.left d w = w ++ [d] by simp [hl,grow],E_grow,add_index]
    have hx (j : ℕ) :
        (a.auxStep d (88+i.val) j).val =
        if j < 88 then 0 else (a.s.trans d i (j-88):ℝ)/a.s.unit := by
      simp only [auxStep,show ¬88+i.val < 83 by omega,show ¬88+i.val < 88 by omega,ite_false]
      split
      · simp
      · simp only [val,max_eq_left (show 1 ≤ a.s.unit from h.unit),Nat.add_sub_cancel_left]
    have hu (j : S) : j.val < 88 := by omega
    have hv (j : Fin 5) : 83+j.val < 88 := by omega
    have ht (j : ℕ) : ¬ 88+j < 88 := by omega
    simp only [hx,hu,hv,ht,ite_true,ite_false,ih]
    rw [hl]
    change _ = (a.s.basis n).col true i (w ++ [d])
    rw [base_append]
    simp [Shell.Side.basis]

end
end Theory.KitaevCut.Inset.Machine.Iron.Rotor
