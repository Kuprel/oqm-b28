import InsetStrictStoreAuxiliary

/-!
# Error of the three auxiliary vectors in the certified basis
-/

set_option autoImplicit false
set_option exponentiation.threshold 1024
namespace Theory.KitaevCut.Inset.Machine.StrictStorage
open Matrix Guard StrictRun Finset
noncomputable section

variable {d : Source} {n : ℕ} {V : Proposal}

theorem input_step (h : Accepted d.s n V) (i : Fin n) (b : Bool) :
    position h ((actual h eps).T b (h.basis i)) = d.s.trans n b i := by
  rw [transition,standard_basis,standard,Pi.basisFun_apply,Matrix.single_vecMul,one_smul]
  rfl

theorem input_col (h : Accepted d.s n V) (i : Fin n) :
    (values h.basis (actual h eps)).v i =
    ∑ j : Fin n, d.s.trans n true i j * (values h.basis (actual h eps)).q j := by
  simp only [values]
  rw [apply_column h,input_step]
  rfl

theorem input_row (h : Accepted d.s n V) (i : Fin n) :
    (values h.basis (actual h eps)).w i =
    ∑ j : Fin n, (values h.basis (actual h eps)).p j * d.s.trans n true j i := by
  change position h ((actual h eps).T true (actual h eps).p) i = _
  rw [transition]
  rfl

theorem Ready.output (hr : Ready d n) (h : Accepted d.s n V) (i : Fin n) :
    (values h.basis (actual h eps)).u i = (trial d n).u i := by
  rw [hr.u]
  simp only [values]
  rw [end_value,input_step]
  rfl

theorem Ready.col (hr : Ready d n) (h : Accepted d.s n V) (hz : StrictRun.Checked d.s n d.t)
    (hn : n ≤ 2^13) (i : Fin n) :
    |(values h.basis (actual h eps)).v i - (trial d n).v i| ≤ 1/2^156 := by
  rw [hr.v,input_col,← sum_sub_distrib,
    show (1:ℝ)/2^156 = 2^13 * (2048 * (1/2^180)) by norm_num]
  apply sum_control (by simpa using hn) _ (by positivity)
  intro j
  rw [← _root_.mul_sub,abs_mul]
  exact mul_le_mul (change_abs d i j) (close_col h hz j) (abs_nonneg _) (by norm_num)

theorem Ready.row (hr : Ready d n) (h : Accepted d.s n V) (hz : StrictRun.Checked d.s n d.t)
    (hn : n ≤ 2^13) (i : Fin n) :
    |(values h.basis (actual h eps)).w i - (trial d n).w i| ≤ 1/2^156 := by
  rw [hr.w,input_row,← sum_sub_distrib,
    show (1:ℝ)/2^156 = 2^13 * (1/2^180 * 2048) by norm_num]
  apply sum_control (by simpa using hn) _ (by positivity)
  intro j
  rw [← _root_.sub_mul,abs_mul]
  exact mul_le_mul (close_row h hz j) (change_abs d j i) (abs_nonneg _) (by positivity)

end
end Theory.KitaevCut.Inset.Machine.StrictStorage
