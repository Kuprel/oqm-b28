import InsetPadLocator

/-!
# Padding preserves the entrywise error
-/
set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace Theory.KitaevCut.Inset.Machine.Iron
open Matrix Board Finset
noncomputable section
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {p : Frame I} {q : Frame J} {v : Frame K} {R : Matrix I J ℝ} {k u : ℕ}
    {A : Board} {a : ℝ}

theorem Near.put_cols {X : Matrix K I ℝ} (h : Near v p A u X a) (l : Loc p q k R)
    (ha : 0 ≤ a) : Near v q (colsPad k p.n A) u (X*R) a := by
  refine ⟨h.fits.cols_pad l.room,h.scale,fun w j => ?_⟩
  by_cases e : k ≤ q.val j ∧ q.val j < k+p.n
  · obtain ⟨i,hi⟩ := p.covers (q.val j - k) (by omega)
    have hh : q.val j = k+p.val i := by omega
    rw [Matrix.sub_apply,l.hit X i j hh,Board.mat,of_apply]
    simp only [colsPad,ite_eq_left e,← hi]
    exact h.close w i
  · rw [Matrix.sub_apply,l.miss X j e]
    simpa only [Board.mat,of_apply,colsPad,ite_eq_right e,Int.cast_zero,zero_div,sub_zero,abs_zero] using ha

theorem Near.put_rows {X : Matrix I K ℝ} (h : Near p v A u X a) (l : Loc p q k R)
    (ha : 0 ≤ a) : Near q v (rowsPad k p.n A) u (Rᵀ*X) a := by
  refine ⟨h.fits.rows_pad _ _,h.scale,fun j w => ?_⟩
  by_cases e : k ≤ q.val j ∧ q.val j < k+p.n
  · obtain ⟨i,hi⟩ := p.covers (q.val j - k) (by omega)
    have hh : q.val j = k+p.val i := by omega
    rw [Matrix.sub_apply,l.at_hit X i j hh,Board.mat,of_apply]
    simp only [rowsPad,ite_eq_left e,← hi]
    exact h.close i w
  · rw [Matrix.sub_apply,l.at_miss X j e]
    simpa only [Board.mat,of_apply,rowsPad,ite_eq_right e,Int.cast_zero,zero_div,sub_zero,abs_zero] using ha

theorem Near.blank (p : Frame I) (q : Frame J) (hu : 0 < u) :
    Near p q Board.zero u 0 0 := by
  refine ⟨Fits.zero_fit _ _,hu,fun i j => ?_⟩
  simp [Board.mat,Board.zero]

theorem Near.identity [DecidableEq I] (p : Frame I) (hu : 0 < u) :
    Near p p (diag u) u 1 0 := by
  have h : ((u:ℤ):ℝ)/u = 1 := by
    rw [Int.cast_natCast,div_self (by positivity)]
  have hh := Near.pure (p := p) (q := p) (diag_fit p.n u) hu
  rw [diag_mat,h,one_smul] at hh
  exact hh

theorem Near.promote {X : Matrix I J ℝ} (h : Near p q A u X a) (hk : 0 < k) :
    Near p q (A.scale k) (u*k) X a :=
  ⟨h.fits.scale_by k,Nat.mul_pos h.scale hk,by rw [recover_at _ _ _ _ hk]; exact h.close⟩

end
end Theory.KitaevCut.Inset.Machine.Iron
