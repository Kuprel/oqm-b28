import CutDual
import Kitaev.FiniteEnergy

/-!
# An explicit energy bound on every finite ring

Only the sign at the corresponding size enters the estimate.
-/
set_option autoImplicit false
namespace Theory.KitaevCut.Reflection
open Matrix Set KitaevLimit KitaevPauli KitaevBlock UnsolvedTargets.Kitaev
open scoped ComplexOrder
noncomputable section
variable {e α s E : ℝ} {n : ℕ}

/-- The gain from the two end moments is strict for a negative signed value. -/
theorem restored_form (he : 0 < e) {u : Cube (n+1) → ℝ} (hu : Good (D e (n+1)) u s) :
    q (A e (n+1)) u = s^2 + 2 + 4*s*(u ⬝ᵥ (T (n+1) *ᵥ u)) := by
  have st := site he (n+1)
  have h : T (n+1) *ᵥ u ⬝ᵥ (L (n+1) *ᵥ u) = -(L (n+1) *ᵥ u ⬝ᵥ (T (n+1) *ᵥ u)) := by
    rw [← symm_dot st.tsym, ← symm_dot (L_symm _), mulVec_mulVec, mulVec_mulVec,
      anti, neg_mulVec, dotProduct_neg]
  rw [q, A, add_mulVec, add_mulVec, hu.eig]
  simp only [add_dotProduct, dotProduct_add, unit_image st.tsym st.tsq,
    unit_image (L_symm _) (L_sq _), dotProduct_smul, smul_dotProduct, smul_eq_mul,
    hu.unit, dotProduct_comm _ u, moments he hu]
  linarith only [h]

theorem cut_trial (hr : 1-α = α*(1+e)) {u : Cube n → ℝ} (hu : u ⬝ᵥ u = 1) :
    cutE α (n+1) ≤ (α^2/2) * q (A e n) u := by
  have estimate := (cut_bottom n α).1.dotProduct_mulVec_nonneg (cast n u)
  rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, nsq_star,
    energy, smul_mulVec, dotProduct_smul, nsq_mulVec (block_herm _ _), smul_eq_mul, smul_eq_mul,
    block_link hr, nsq_smul, nsq_cast, nsq_cast, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    mul_pow, pow_two (sgn _), sgn_sq, one_mul, hu] at estimate
  have r := (Complex.le_def.mp estimate).1
  simp [pow_two] at r
  unfold q
  linarith only [r]

theorem ring_trial (he : 0 < e) (ha : α ∈ Ioo (0:ℝ) (1/2))
    (hr : 1-α = α*(1+e)) {u : Cube (n+2) → ℝ} (hu : Good (D e (n+2)) u s)
    (hs : s < 0) (hE : ground (n+3) α E) :
    0 < E ∧ E < (α^2/2) * (3+s^2) := by
  refine ⟨Ring.energy_pos (by omega) ha hE, ?_⟩
  have f := flip_pos he hu
  have g := cut_trial hr hu.unit
  rw [restored_form he hu] at g
  have h := (ring_bounds (Ioo_subset_Icc_self ha) n).2
  rw [KitaevBound.ground_unique hE (ring_ground α n)]
  have m := mul_neg_of_pos_of_neg (pow_pos ha.1 2) (mul_neg_of_neg_of_pos hs f)
  linarith only [h, m, g]

end
end Theory.KitaevCut.Reflection

