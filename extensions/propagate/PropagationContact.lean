import BoundaryLocal

/-!
# Comparison at points of contact

A matrix with nonpositive off-diagonal entries sends a nonnegative
function to a nonpositive value at its zeros. Applying this to a
positive part gives a comparison without a spectral gap estimate.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Propagation
open Filter Matrix Join Set KitaevLimit _root_.Theory.KitaevCut.Localization Splice Descent Boundary
open scoped Topology Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {M : Matrix ι ι ℝ} {u v f : ι → ℝ}

omit [DecidableEq ι] in
theorem contact_at (hn : Neg M) (hle : f ≤ v) {i : ι} (he : f i = v i) :
    (M *ᵥ v) i ≤ (M *ᵥ f) i := by
  apply Finset.sum_le_sum
  intro j _
  by_cases e : i = j
  · subst j; rw [he]
  exact mul_le_mul_of_nonpos_left (hle j) (hn i j e)

theorem contact (hs : Mᵀ = M) (hn : Neg M) (hu : 0 ≤ u) (hf : 0 ≤ f)
    (ha : 0 ≤ M *ᵥ u) (hb : 0 ≤ M *ᵥ v) (hc : r • v ≤ M *ᵥ f)
    (hr : 0 ≤ r) (hh : 0 ≤ h) :
    r*h*(u ⬝ᵥ v) ≤ r*(u ⬝ᵥ f) + h^2*(u ⬝ᵥ (M *ᵥ v)) := by
  let z : ι → ℝ := fun i => max (h*v i - f i) 0
  have zp : 0 ≤ z := fun i => le_max_right _ _
  have hz : h • v - f ≤ z := fun i => le_max_left _ _
  have comp : h • (M *ᵥ z) + (r*h) • v ≤ r • f + h^2 • (M *ᵥ v) := by
    intro i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rcases le_total (f i) (h*v i) with hi|hi
    · have hle := contact_at hn hz (i := i) (max_eq_left (sub_nonneg.mpr hi)).symm
      rw [mulVec_sub,mulVec_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hle
      have hc' : r*v i ≤ (M *ᵥ f) i := hc i
      have he := mul_le_mul_of_nonneg_left (hle.trans (sub_le_sub_left hc' _)) hh
      linarith only [he,mul_nonneg hr (show 0 ≤ f i from hf i)]
    · have hle := contact_at hn zp (i := i) (max_eq_right (sub_nonpos.mpr hi)).symm
      rw [mulVec_zero] at hle
      have he := mul_nonpos_of_nonneg_of_nonpos hh (show (M *ᵥ z) i ≤ 0 from hle)
      linarith only [he,mul_le_mul_of_nonneg_left hi hr,
        mul_nonneg (sq_nonneg h) (show 0 ≤ (M *ᵥ v) i from hb i)]
  have he := dotProduct_le_dotProduct_of_nonneg_left comp hu
  simp only [dotProduct_add,dotProduct_smul,smul_eq_mul] at he
  rw [symm_dot hs u z] at he
  exact (le_add_of_nonneg_left (mul_nonneg hh (dotProduct_nonneg_of_nonneg ha zp))).trans he

end
end Theory.KitaevCut.Propagation
