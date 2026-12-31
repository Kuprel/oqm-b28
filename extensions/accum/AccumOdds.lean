import AccumLimit

/-!
# A matrix comparison for the singleton-to-empty ratio
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Accum
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

variable {u : Vec n}

def record (P : Mat n) : ℝ := (P *ᵥ free n) (vac n)

def renew (n : ℕ) := vecMulVec (free n) (PinRow.empty n)

theorem renew_act (x : Vec n) : renew n *ᵥ x = x (vac n) • free n := by
  rw [renew,vecMulVec_mulVec,PinRow.empty,single_dotProduct,one_mul]
  ext
  simp [mul_comm]

theorem record_cont (n : ℕ) : Continuous (record (n:=n)) := by
  have hc : Continuous (fun M : Mat n => M *ᵥ free n) :=
    continuous_id.matrix_mulVec continuous_const
  exact (continuous_apply _).comp hc

theorem record_join (P C : Mat n) :
    record (P * renew n * C) = record P * record C := by
  rw [record,← mulVec_mulVec,← mulVec_mulVec,renew_act,mulVec_smul,Pi.smul_apply,smul_eq_mul]
  exact mul_comm _ _

theorem record_diff (t : ℝ) (P C : Mat n) :
    record (D t n * C * renew n * P) - record (C * renew n * (D t n * P)) =
      t * gain (P *ᵥ free n) (C *ᵥ free n) := by
  rw [record_join,record_join]
  simp only [record,← mulVec_mulVec,vac_apply,gain]
  ring

theorem record_finish (hu : Good (D t n) u 0) :
    record (finish u) = (u ⬝ᵥ (direction n *ᵥ u) - 1) * record (project u) := by
  simp only [record,finish,← mulVec_mulVec,sub_mulVec,project_act,mulVec_smul,
    smul_eq_mul,Pi.sub_apply,Pi.smul_apply,hu.unit,skew_vac,skew_form]
  ring

theorem project_value (ht : 0 < t) (hu : Good (D t n) u 0) : 0 < record (project u) := by
  rw [record,project_act,Pi.smul_apply,smul_eq_mul]
  exact mul_pos (free_pos ht hu) (hu.pos (site ht n).neg (site ht n).conn _)

theorem change_limit (ht : 0 < t) (hu : Good (D t n) u 0) :
    Tendsto (fun k : ℕ => t * gain (kernel t n ^ k *ᵥ free n) (marked t n k *ᵥ free n)) atTop
      (𝓝 ((u ⬝ᵥ (direction n *ᵥ u) - 1) * record (project u)^2)) := by
  have h := ((marked_limit ht hu).mul_const (renew n)).mul (all_limit ht hu)
  have h' := at_end ht hu (renew n)
  have hz := ((record_cont n).tendsto _).comp h
  have he := ((record_cont n).tendsto _).comp h'
  have h0 : record (0 : Mat n) = 0 := by rw [record,zero_mulVec,Pi.zero_apply]
  have hv := hz.sub he
  simp only [Function.comp_def,record_diff,h0,sub_zero] at hv
  rw [record_join,record_finish hu,mul_assoc,← sq] at hv
  exact hv

end
end Theory.KitaevCut.Accum
