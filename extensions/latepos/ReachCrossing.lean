import ReachCost

/-!
# Gaining a set bit requires a move at one of two adjacent positions
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Reach
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

variable {x : Vec n}

theorem plain_cost (i : ℕ) (hx : 0 ≤ x) :
    selectAt i (plain n *ᵥ x) ≤ plain n *ᵥ selectAt i x + (4:ℝ) • fee x i := by
  induction n generalizing i with
  | zero =>
    rw [plain_zero,zero_mulVec,zero_mulVec,zero_add]
    exact (choose_le _ le_rfl).trans (smul_nonneg (by norm_num) (fee_pos _ hx))
  | succ n ih =>
    cases i with
    | zero =>
      rw [fee,smul_zero,add_zero]
      apply cmp_halves
      · rw [(select_zero _).1,(halves_plain _).1,(select_zero _).1,mulVec_zero,
          smul_zero,add_zero]
      · rw [(select_zero _).2,(halves_plain _).2,(halves_plain (selectAt 0 x)).2,
          (select_zero _).2]
    | succ i =>
      apply cmp_halves
      · rw [(select_succ ..).1,(halves_plain _).1,sum_kept,(halves_plain _).1,
          (select_succ ..).1,sc_top,(fee_next ..).1,choose_add,choose_smul]
        have h : 0 ≤ (if i < 2 then J n *ᵥ kept x else 0) := by
          split
          · exact J_pos (keep_pos hx)
          · exact le_rfl
        intro a
        have e := ih i (keep_pos hx) a
        have hh : (0:ℝ) ≤ _ := h a
        simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at e ⊢
        linarith only [e,hh]
      · rw [(select_succ ..).2,(halves_plain _).2,sum_added,(halves_plain _).2,
          (select_succ ..).2,sc_bot,(fee_next ..).2,choose_add,choose_smul]
        intro a
        have e := ih i (add_pos hx) a
        have h := J_fee i (add_pos hx) a
        simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at e h ⊢
        linarith only [e,h]

theorem paint_cost (i : ℕ) (hx : 0 ≤ x) :
    selectAt i (paint n *ᵥ x) ≤ paint n *ᵥ selectAt i x + (2:ℝ) • fare x i := by
  induction n generalizing i with
  | zero =>
    rw [paint_zero,zero_mulVec,zero_mulVec,zero_add]
    exact (choose_le _ le_rfl).trans (smul_nonneg (by norm_num) (fare_pos _ hx))
  | succ n ih =>
    cases i with
    | zero =>
      simp only [fare,pair0]
      apply cmp_halves
      · rw [(select_zero _).1,sum_kept,(halves_paint _).1,(select_zero _).1,
          (select_zero _).2,sc_top,(halves_J _).1,mulVec_zero,smul_zero,zero_add,zero_add]
        have ht := smul_nonneg (by norm_num : (0:ℝ) ≤ 2) (T_pos (add_pos hx))
        exact add_nonneg ht ht
      · rw [(select_zero _).2,(halves_paint _).2,sum_added,(halves_paint _).2,
          (select_zero _).1,(select_zero _).2,sc_bot,(halves_J _).2,mulVec_zero,smul_zero,zero_add]
        exact le_of_eq (add_comm _ _)
    | succ i =>
      apply cmp_halves
      · rw [(select_succ ..).1,(halves_paint _).1,sum_kept,(halves_paint _).1,
          (select_succ ..).1,(select_succ ..).2,sc_top,(fare_next ..).1,
          choose_add,choose_add,choose_smul,choose_smul]
        intro a
        have e := ih i (keep_pos hx) a
        have h := T_fee i (add_pos hx) a
        simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at e h ⊢
        linarith only [e,h]
      · rw [(select_succ ..).2,(halves_paint _).2,sum_added,(halves_paint _).2,
          (select_succ ..).1,(select_succ ..).2,sc_bot,(fare_next ..).2,choose_add,choose_smul]
        intro a
        have e := ih i (add_pos hx) a
        have h := T_fee i (keep_pos hx) a
        simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at e h ⊢
        linarith only [e,h]

theorem walk_cost (ht : 0 < t) (i : ℕ) (hx : 0 ≤ x) :
    selectAt i (walk n t *ᵥ x) ≤ walk n t *ᵥ selectAt i x + (4+2*t) • fare x i := by
  have hw : walk n t = 1 + (plain n + t • paint n) := rfl
  rw [hw,add_mulVec,one_mulVec,add_mulVec,smul_mulVec,choose_add,choose_add,choose_smul,
    add_mulVec,one_mulVec,add_mulVec,smul_mulVec]
  intro a
  have ha := plain_cost i hx a
  have hb := paint_cost i hx a
  have hc := fee_le i hx a
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at ha hb ⊢
  linarith only [ha,mul_le_mul_of_nonneg_left hb ht.le,hc]

end
end Theory.KitaevCut.Reach
