import PowerWordsChoose

/-! Use either the empty state or the constant state, independently at each end. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.PowerWords
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p h : ℝ} {u v w : V n} {K c b : ℝ}


open Turn MarkedOverlap WeakBond Splice
variable {x : V m} {y : V n}

open WeakArm
variable {R : Mat n} {d : ℝ}

open AnchorPower

def seed (n : ℕ) (b : Bool) : V n :=
  if b then fun _ => 1 else AnchorPower.start n

open AnchorAngle in
theorem dual_start (n : ℕ) :
    (W n)ᵀ *ᵥ AnchorPower.start n = f^n • seed n true := by
  ext x
  simp [AnchorPower.start,seed,mulVec,Matrix.transpose_apply,vacuum_row]

open AnchorAngle in
theorem dual_step (n : ℕ) (t : ℝ) :
    Commute (W n)ᵀ (step t n) := by
  have e : Commute (W n)ᵀ (D t n) := (transposed t n).charge
  rw [step]
  apply Commute.sub_right
  · show _ * _ = _ * _
    rw [mul_smul_comm,smul_mul_assoc,mul_one,one_mul]
  · exact e.mul_right e

def run (t : ℝ) (n : ℕ) (b : Bool) (j : ℕ) :=
  ((shift t n)⁻¹^j) • ((step t n ^ j) *ᵥ seed n b)

open AnchorAngle in
theorem run_dual (t : ℝ) (n j : ℕ) :
    (W n)ᵀ *ᵥ orbit t n j = f^n • run t n true j := by
  rw [orbit,mulVec_smul,mulVec_mulVec,((dual_step n t).pow_right j).eq,
    ← mulVec_mulVec,dual_start,mulVec_smul,run,smul_comm]

open AnchorAngle in
theorem converge (ht : 0 < t) (hu : Good (D t n) u 0) (b : Bool) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (run t n b) atTop (𝓝 (c • u)) := by
  have pos := hu.pos (site ht _).neg (site ht _).conn (vac _)
  cases b with
  | false => exact ⟨_,pos,AnchorPower.limit ht hu⟩
  | true =>
    have eq : (W n)ᵀ *ᵥ u = u := by
      have h : W n *ᵥ u = u := by rw [apply_W,ReflectCut.fixed ht hu]
      calc
        _ = (W n)ᵀ *ᵥ (W n *ᵥ u) := by rw [h]
        _ = u := by rw [mulVec_mulVec,W_norm,one_mulVec]
    have fp := pow_pos f_pos n
    have cc : Continuous fun x : V n => (f^n)⁻¹ • ((W n)ᵀ *ᵥ x) :=
      by unfold Matrix.mulVec dotProduct; fun_prop
    refine ⟨_,mul_pos (inv_pos.mpr fp) pos,?_⟩
    have hl := cc.continuousAt.tendsto.comp (AnchorPower.limit ht hu)
    simpa only [Function.comp_def,mulVec_smul,eq,run_dual,inv_smul_smul₀ fp.ne',smul_smul]
      using hl

end
end Theory.KitaevCut.PowerWords
