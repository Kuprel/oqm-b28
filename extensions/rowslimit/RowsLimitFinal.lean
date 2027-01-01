import RowsLimitCompare

/-!
# The compressed coefficient tables cannot exist at unbounded sizes
-/

set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace Theory.KitaevPauli.Ring.RowsLimit
open KitaevCut UnsolvedTargets ConeLimit Single GreenLimit GreenRows
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology MatrixOrder
noncomputable section

variable {n N : ℕ} {a b c t α β : ℝ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {label : Survival.Config n → ι} {Z V A B : Matrix ι ι ℝ}

theorem impossible (hn : 10^130 ≤ n+3) : ¬ GreenRows.Valid n := by
  rintro ⟨ι,inst,d,label,Z,V,m,C,P,h,hc⟩
  have ha : 0 < arg n (5/11) :=
    mul_pos (count_pos n) (Survival.parameter_pos (by constructor <;> norm_num))
  have hab : arg n (5/11) ≤ arg n (9/20) :=
    mul_le_mul_of_nonneg_left (Survival.parameter_order
      (by constructor <;> norm_num) (by norm_num)) (count_pos n).le
  obtain ⟨i,j,hi⟩ := violation hn h (hc.right (ha.trans_le hab)) (hc.right ha)
    (t := 1) (by constructor <;> norm_num)
  rw [one_mul] at hi
  exact (hc.order ha hab i j).not_gt hi

theorem bounded : ¬ GreenRows.Unbounded := by
  intro h
  obtain ⟨n,hn,hv⟩ := h (10^130)
  exact impossible (hn.trans (Nat.le_add_right n 3)) hv

end
end Theory.KitaevPauli.Ring.RowsLimit
