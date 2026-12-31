import DriftProduct

/-!
# The comparison of endpoint fractions at any signed value
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Drift
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

variable {u : Vec n}

theorem center_diff (t s : ℝ) (P C : Mat n) :
    record (centered n t s * C * renew n * P) - record (C * renew n * (centered n t s * P)) =
      t * gain (P *ᵥ free n) (C *ᵥ free n) := by
  rw [record_join,record_join]
  simp only [record,← mulVec_mulVec,centered,sub_mulVec,smul_mulVec,one_mulVec,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,vac_apply,gain]
  ring

theorem final_value (hu : Good (D t n) u s) :
    record (finish u) = (u ⬝ᵥ (direction n *ᵥ u) - 1) * record (project u) := by
  simp only [record,finish,← mulVec_mulVec,sub_mulVec,project_act,mulVec_smul,
    smul_eq_mul,Pi.sub_apply,Pi.smul_apply,hu.unit,skew_vac,skew_form]
  ring

theorem start_pos (ht : 0 < t) (hu : Good (D t n) u s) : 0 < record (project u) := by
  rw [record,project_act,Pi.smul_apply,smul_eq_mul]
  exact mul_pos (free_pos ht hu) (hu.pos (site ht n).neg (site ht n).conn _)

theorem odds_limit (ht : 0 < t) (hu : Good (D t n) u s) :
    Tendsto (fun k : ℕ => t * gain (step n t s ^ k *ᵥ free n) (word n t s k *ᵥ free n)) atTop
      (𝓝 ((u ⬝ᵥ (direction n *ᵥ u) - 1) * record (project u)^2)) := by
  have h := ((word_limit ht hu).mul_const (renew n)).mul (step_limit ht hu)
  have h' := small_end ht hu (renew n)
  have hz := ((record_cont n).tendsto _).comp h
  have he := ((record_cont n).tendsto _).comp h'
  have h0 : record (0 : Mat n) = 0 := by rw [record,zero_mulVec,Pi.zero_apply]
  have hv := hz.sub he
  simp only [Function.comp_def,center_diff,h0,sub_zero] at hv
  rw [record_join,final_value hu,mul_assoc,← sq] at hv
  exact hv

end
end Theory.KitaevCut.Drift
