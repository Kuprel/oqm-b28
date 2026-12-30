import PropagationSparse

/-!
# Positivity and bounds for a linear solve

A positive part estimate uses only the signs of the off-diagonal entries.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Susceptibility
open Filter Matrix Join Set KitaevLimit _root_.Theory.KitaevCut.Localization Splice Descent Boundary Propagation
open scoped Topology Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

def clip {ι : Type} (v : ι → ℝ) (a : ι → ℝ) : ι → ℝ :=
  fun i => max (v i - a i) 0

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} {u v f : ι → ℝ}

omit [Fintype ι] [DecidableEq ι] in
theorem clip_pos (v f : ι → ℝ) : 0 ≤ clip v f := fun _ => le_max_right _ _

omit [Fintype ι] [DecidableEq ι] in
theorem clip_ge (v f : ι → ℝ) : v - f ≤ clip v f := fun _ => le_max_left _ _

omit [DecidableEq ι] in
theorem clip_estimate (hm : Neg M) (v f : ι → ℝ) :
    clip v f ⬝ᵥ (M *ᵥ clip v f) ≤ clip v f ⬝ᵥ (M *ᵥ (v-f)) := by
  apply Finset.sum_le_sum
  intro i _
  rcases le_total (f i) (v i) with he|he
  · exact mul_le_mul_of_nonneg_left (contact_at hm (clip_ge v f)
      (max_eq_left (sub_nonneg.mpr he)).symm) (clip_pos v f i)
  · rw [show clip v f i = 0 from max_eq_right (sub_nonpos.mpr he),zero_mul,zero_mul]

omit [DecidableEq ι] in
def Lower (M : Matrix ι ι ℝ) (b : ℝ) : Prop :=
  ∀ v, b * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M *ᵥ v)

theorem invertible (hm : Lower M b) (hb : 0 < b) : IsUnit M.det := by
  apply M.isUnit_iff_isUnit_det.mp
  apply mulVec_injective_iff_isUnit.mp
  intro u v he
  have h := hm (u-v)
  rw [mulVec_sub,he,sub_self,dotProduct_zero] at h
  exact sub_eq_zero.mp (dot_self_eq_zero' (le_antisymm
    (nonpos_of_mul_nonpos_right h hb) (dot_self_nonneg _)))

theorem solve (hm : Lower M b) (hb : 0 < b) (v : ι → ℝ) :
    M *ᵥ (M⁻¹ *ᵥ v) = v := by
  rw [mulVec_mulVec,mul_nonsing_inv _ (invertible hm hb),one_mulVec]

theorem maximum (hm : Lower M b) (hb : 0 < b) (hn : Neg M)
    (h : M *ᵥ u ≤ M *ᵥ v) : u ≤ v := by
  have a := (hm _).trans (clip_estimate hn u v)
  rw [mulVec_sub] at a
  have c := dotProduct_le_dotProduct_of_nonneg_left (sub_nonpos.mpr h) (clip_pos u v)
  rw [dotProduct_zero] at c
  have e : clip u v = 0 := dot_self_eq_zero' (le_antisymm
    (nonpos_of_mul_nonpos_right (a.trans c) hb) (dot_self_nonneg _))
  exact sub_nonpos.mp ((clip_ge u v).trans e.le)

theorem solve_pos (hm : Lower M b) (hb : 0 < b) (hn : Neg M)
    (hf : 0 ≤ f) : 0 ≤ M⁻¹ *ᵥ f := by
  apply maximum hm hb hn
  rwa [mulVec_zero,solve hm hb]

theorem lower_norm (hb : 0 < b) (h : b * (v ⬝ᵥ v) ≤ v ⬝ᵥ u) :
    b^2 * (v ⬝ᵥ v) ≤ u ⬝ᵥ u := by
  have a := dot_self_nonneg (u - b • v)
  simp only [sub_dotProduct,dotProduct_sub,dotProduct_smul,smul_dotProduct,
    smul_eq_mul,dotProduct_comm u v] at a
  linarith only [a,mul_le_mul_of_nonneg_left h hb.le]

theorem solve_bound (hm : Lower M b) (hb : 0 < b) (u : ι → ℝ) :
    b^2 * ((M⁻¹ *ᵥ u) ⬝ᵥ (M⁻¹ *ᵥ u)) ≤ u ⬝ᵥ u := by
  apply lower_norm hb
  simpa only [solve hm hb] using hm (M⁻¹ *ᵥ u)

end
end Theory.KitaevCut.Susceptibility
