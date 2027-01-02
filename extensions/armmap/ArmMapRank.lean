import ArmMapPair

/-! Sharpness by positive rank-one comparisons. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Theory.KitaevCut.ArmMap
open ArmDrop Matrix Filter Set Join KitaevLimit Splice Theory.KitaevCut.Localization
open scoped Topology Real
noncomputable section

variable {n : ℕ} {t a r s p x y K c b : ℝ} {u v : Cube n → ℝ}
variable {H R : ℝ}

variable {m : ℕ} {w : Cube m → ℝ}
theorem scalar (h : s < K ∨ 0 < r) :
    ∃ c : ℝ, 0 < c ∧ s < K + c*r := by
  rcases le_or_gt r 0 with hr|hr
  · have hs := h.resolve_right hr.not_gt
    have hd : 0 < 1-r := by linarith
    refine ⟨(K-s)/(1-r),div_pos (by linarith) hd,?_⟩
    field_simp
    linarith
  · refine ⟨max 1 ((s-K+1)/r),lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
    linarith only [(div_le_iff₀ hr).mp (le_max_right (1:ℝ) ((s-K+1)/r))]

theorem rank (ha : 0 < a) (hb : 0 < b)
    (hu : Good (arm a n) u s) (hw : Good (D b m) w r)
    (h : s < K ∨ 0 < r) : ∃ Z W : Rect n m, Solid a b K Z W := by
  obtain ⟨Y,hY⟩ := has_site ha n
  obtain ⟨c,hc,hs⟩ := scalar h
  refine ⟨vecMulVec u w,c • vecMulVec u w,fun i j => ?_⟩
  have hp := mul_pos (hu.pos hY.neg hY.conn i) (hw.pos (site hb m).neg (site hb m).conn j)
  refine ⟨hp,mul_pos hc hp,?_⟩
  rw [mul_vecMulVec,hu.eig,Matrix.smul_mul,vecMulVec_mul,← mulVec_transpose,(site hb m).dsym,
    hw.eig,Matrix.smul_apply,vecMulVec_apply,vecMulVec_apply,vecMulVec_apply,
    Pi.smul_apply,Pi.smul_apply]
  simp only [smul_eq_mul]
  linarith only [mul_lt_mul_of_pos_right hs hp]

theorem upper_iff (ha : 0 < a) (hb : 0 < b)
    (hu : Good (arm a n) u s) (hw : Good (D b m) w r) :
    Upper a b K n m ↔ s ≤ K ∨ 0 < r := by
  refine ⟨fun h => or_iff_not_imp_right.mpr fun hr => bound ha hb hu hw h (le_of_not_gt hr),?_⟩
  rintro (h|h)
  · obtain ⟨Y,hY⟩ := has_site ha n
    have hp (i j) := mul_pos (hu.pos hY.neg hY.conn i) (hw.pos (site hb m).neg (site hb m).conn j)
    refine ⟨vecMulVec u w,0,fun i j => (hp i j).le,⟨vac n,vac m,hp _ _⟩,
      fun i j => le_rfl,fun i j => ?_⟩
    rw [mul_vecMulVec,hu.eig,Matrix.zero_mul,Matrix.zero_apply,add_zero,vecMulVec_apply,
      vecMulVec_apply,Pi.smul_apply,smul_eq_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_right h (hp i j).le
  · obtain ⟨_,_,h'⟩ := rank ha hb hu hw (K := K) (.inr h)
    exact h'.upper

end
end Theory.KitaevCut.ArmMap
