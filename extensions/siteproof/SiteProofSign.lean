import TiltFieldTest

/-!
# One vector proves a positive local slope and excludes all directed returns
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevCut.SiteProof
open Matrix Filter Set Join KitaevLimit OneField Split TiltField Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i m : ℕ} {t a r s p : ℝ}

variable {u a₀ v : Cube n → ℝ}

structure Witness (t : ℝ) (i : ℕ) (u a₀ : Cube n → ℝ) : Prop where
  sign : ∀ x, 0 ≤ ((raise n i)ᵀ *ᵥ a₀) x
  margin : ∀ x, 0 < ((raise n i)ᵀ *ᵥ u + D t n *ᵥ a₀) x

theorem Witness.pair (w : Witness t i u a₀) (ht : 0 < t)
    (hr : 0 ≤ r) (hv : Positive (chargeAt t r n i) v 0) :
    0 < u ⬝ᵥ (raise n i *ᵥ v) := by
  have h := overlap hv.pos w.margin
  have e : D t n *ᵥ v = -(r • (raise n i *ᵥ v)) := by
    have d := hv.eig
    rw [chargeAt,zero_smul,add_mulVec,smul_mulVec,add_eq_zero_iff_eq_neg] at d
    exact d
  have f : 0 ≤ a₀ ⬝ᵥ (raise n i *ᵥ v) := by
    rw [dotProduct_mulVec,← mulVec_transpose]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (w.sign x) (hv.pos x).le
  rw [add_dotProduct,mulVec_transpose,← dotProduct_mulVec,
    ← (site ht n).dsym,mulVec_transpose,← dotProduct_mulVec,e,dotProduct_neg,
    dotProduct_smul,smul_eq_mul] at h
  exact lt_of_lt_of_le h (add_le_of_nonpos_right (neg_nonpos.mpr (mul_nonneg hr f)))

theorem Witness.strict (w : Witness t i u a₀) (ht : 0 < t)
    (hi : i < n) (hu : Good (D t n) u 0) :
    0 < u ⬝ᵥ (spin n i *ᵥ u) := by
  have st := site ht n
  have hp : Positive (chargeAt t 0 n i) u 0 :=
    ⟨hu.pos st.neg st.conn,by rw [chargeAt,zero_smul,add_zero,hu.eig]⟩
  rw [half hi]
  exact mul_pos (by norm_num) (w.pair ht le_rfl hp)

theorem Witness.excludes (w : Witness t i u a₀) (ht : 0 < t)
    (hu : Good (D t n) u 0) (hr : 0 < r) (hv : Positive (chargeAt t r n i) v 0) :
    False := by
  have e := TiltField.pair ht hu hv
  rw [zero_mul] at e
  exact (mul_pos hr (w.pair ht hr.le hv)).ne' e

theorem Witness.rescale (ha : 0 < a) (w : Witness t i (a • u) a₀) :
    Witness t i u (a⁻¹ • a₀) := by
  have hi := inv_pos.mpr ha
  constructor
  · intro x
    rw [mulVec_smul,Pi.smul_apply,smul_eq_mul]
    exact mul_nonneg hi.le (w.sign x)
  · intro x
    have e := mul_pos hi (w.margin x)
    rw [mulVec_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,inv_mul_cancel_left₀ ha.ne'] at e
    rw [mulVec_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact e

end
end Theory.KitaevCut.SiteProof
