import HitFirst

/-!
# Two finite renewal inequalities
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Hit
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y α β d : ℝ}

theorem visits_short (ha : α ∈ Ioo (0:ℝ) (1/2)) (hb : 0 ≤ b) (n k : ℕ) :
    visits α b n (k+1) ≤ singles n + series α b n k • first α b n k := by
  induction k with
  | zero =>
    simp only [visits,first,step,mulVec_zero,smul_zero,add_zero,le_refl]
  | succ k ih =>
    have he : visits α b n (k+1) ≤
        series α b n (k+1) • (singles n + mask (first α b n k)) := by
      intro x
      rcases single_cases x with ⟨i,rfl⟩|hx
      · simp only [visit_point,Pi.smul_apply,Pi.add_apply,single_point,mask_point,
          smul_eq_mul,add_zero,mul_one,le_refl]
      have hl := ih x
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hx,zero_add,mask,zero_ne_one,ite_false] at hl ⊢
      exact hl.trans (mul_le_mul_of_nonneg_right
        (series_mono ha hb n (Nat.le_succ _)) (first_nn ha hb n k x))
    rw [visits.eq_2 α b n (k+1),first,smul_comm (series _ _ _ _),← step_smul α (series α b n (k+1))]
    exact add_le_add_right (smul_le_smul_of_nonneg_left (step_order ha he) hb) _

theorem renewal_upper (ha : α ∈ Ioo (0:ℝ) (1/2)) (hb : 0 ≤ b) (n k : ℕ) :
    series α b n (k+1) ≤ 1 + series α b n k * f α b n k := by
  have h := visits_short ha hb n k (point 0)
  rw [Pi.add_apply,single_point,Pi.smul_apply] at h
  exact h

theorem visits_long (ha : α ∈ Ioo (0:ℝ) (1/2)) (hb : 0 ≤ b) (n m k : ℕ) :
    singles n + series α b n m • first α b n k ≤ visits α b n (m+k+1) := by
  induction k with
  | zero =>
    simp only [first,smul_zero,add_zero]
    rw [visits.eq_2]
    have hl : (0 : Vec n) ≤ visits α b n m := by
      induction m with
      | zero => exact le_rfl
      | succ m hi => rw [visits];exact add_nonneg (singles_nonneg n) (smul_nonneg hb (step_pos ha hi))
    exact le_add_of_nonneg_right (smul_nonneg hb (step_pos ha hl))
  | succ k ih =>
    have he : series α b n m • (singles n + mask (first α b n k)) ≤ visits α b n (m+k+1) := by
      intro x
      rcases single_cases x with ⟨i,rfl⟩|hx
      · simp only [visit_point,Pi.smul_apply,Pi.add_apply,single_point,mask_point,
          smul_eq_mul,add_zero,mul_one]
        exact series_mono ha hb n (by omega)
      simpa only [Pi.add_apply,Pi.smul_apply,hx,zero_add,mask,zero_ne_one,ite_false] using ih x
    rw [← Nat.add_assoc m k 1,visits.eq_2,first,smul_comm (series _ _ _ _),← step_smul]
    exact add_le_add_right (smul_le_smul_of_nonneg_left (step_order ha he) hb) _

theorem renewal_lower (ha : α ∈ Ioo (0:ℝ) (1/2)) (hb : 0 ≤ b) (n m k : ℕ) :
    1 + series α b n m * f α b n k ≤ series α b n (m+k+1) := by
  have h := visits_long ha hb n m k (point 0)
  rw [Pi.add_apply,single_point,Pi.smul_apply] at h
  exact h

end
end Theory.KitaevPauli.Ring.Hit
