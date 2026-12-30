import CutPin
import Kitaev.FiniteEnergy

/-!
# Testing the physical ring at the zero of a boundary interpolation
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Theory.KitaevCut.Unpin
open Matrix Set
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {B X Y : Matrix ι ι ℝ} {e t s : ℝ}

open KitaevLimit KitaevPauli KitaevBlock UnsolvedTargets.Kitaev
open scoped ComplexOrder
variable {α E : ℝ} {n : ℕ}

private theorem anti (n : ℕ) : T (n+1) * L (n+1) = -(L (n+1) * T (n+1)) := by
  change (fromBlocks 0 1 1 0 * fromBlocks (L n) 0 0 (-L n) :
    Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ) =
    -(fromBlocks (L n) 0 0 (-L n) * fromBlocks 0 1 1 0)
  erw [fromBlocks_multiply, fromBlocks_multiply]
  ext (x|x) (y|y) <;> simp
private theorem cut_trial (hr : 1-α = α*(1+e)) {u : Cube n → ℝ} (hu : u ⬝ᵥ u = 1) :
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

theorem pin_cost (he : 0 < e) {u : Cube (n+1) → ℝ}
    (hu : Good (path (D e (n+1)) (T (n+1)) t) u 0) :
    q (A e (n+1)) u = 1+(1-t)^2 := by
  have st := site he (n+1)
  have h : T (n+1) *ᵥ u ⬝ᵥ (L (n+1) *ᵥ u) = -(L (n+1) *ᵥ u ⬝ᵥ (T (n+1) *ᵥ u)) := by
    rw [← symm_dot st.tsym, ← symm_dot (L_symm _), mulVec_mulVec, mulVec_mulVec,
      anti, neg_mulVec, dotProduct_neg]
  have z : D e (n+1) *ᵥ u = -(t • (T (n+1) *ᵥ u)) := by
    have h0 := hu.eig
    rw [path,add_mulVec,smul_mulVec,zero_smul] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have a : A e (n+1) *ᵥ u = (1-t) • (T (n+1) *ᵥ u) + L (n+1) *ᵥ u := by
    rw [A,add_mulVec,add_mulVec,z,sub_smul,one_smul]
    abel
  rw [q,a]
  simp only [add_dotProduct,dotProduct_add,dotProduct_smul,smul_dotProduct,
    smul_eq_mul,unit_image st.tsym st.tsq,unit_image (L_symm _) (L_sq _),hu.unit,h]
  ring

theorem finite (he : 0 < e) (ha : α ∈ Ioo (0:ℝ) (1/2)) (hr : 1-α = α*(1+e))
    (hn : NegativeAt e (n+2)) (hE : ground (n+3) α E) :
    0 < E ∧ E < 3*α^2/2 := by
  obtain ⟨t,ht,u,hu⟩ := crossing (site he (n+2)) he hn
  have h := cut_trial hr hu.unit
  rw [pin_cost he hu] at h
  have hh : (1-t)^2 < 1 := by nlinarith [ht.1,ht.2]
  have hc := ring_bounds (Ioo_subset_Icc_self ha) n
  refine ⟨Ring.energy_pos (by omega) ha hE,?_⟩
  rw [KitaevBound.ground_unique hE (ring_ground _ _)]
  linarith only [hc.2,h,mul_lt_mul_of_pos_left hh (pow_pos ha.1 2)]

theorem restored (ha : α ∈ Ioo (0:ℝ) (1/2)) (hz : densityE α = 0)
    (hE : ground (n+3) α E) :
    0 < E ∧ E < 3*α^2/2 := by
  let e := (1-2*α)/α
  have he : 0 < e := div_pos (by linarith [ha.2]) ha.1
  have hr : 1-α = α*(1+e) := by
    unfold e
    field_simp [ha.1.ne']
    ring
  have hb : bulk e = 0 := by
    have h : 1/(2+e) = α := (div_eq_iff (by positivity : 2+e ≠ 0)).mpr (by linarith)
    rwa [bulk, h]
  exact finite he ha hr (negative_of_zero he hb _) hE


/-- This test involves the actual periodic ground energies. A single
violation of the strict upper bound certifies positive bulk density. -/
theorem restored_iff (ha : α ∈ Ioo (0:ℝ) (1/2)) :
    densityE α = 0 ↔ ∀ m E, ground (m+3) α E → E < 3*α^2/2 := by
  constructor
  · exact fun hz _ _ hE => (restored ha hz hE).2
  intro h
  have h1 := Ioo_subset_Icc_self ha
  refine le_antisymm ?_ (density_nonneg h1)
  by_contra! hp
  obtain ⟨m,hm⟩ := exists_nat_gt ((3*α^2/2 + 9)/densityE α)
  have hr := (abs_le.mp (KitaevLimit.ring_error h1 m)).1
  push_cast at hr
  linarith [h m _ (ring_ground α m), (div_lt_iff₀ hp).mp hm]

theorem positive_iff (ha : α ∈ Ioo (0:ℝ) (1/2)) :
    0 < densityE α ↔ ∃ m E, ground (m+3) α E ∧ 3*α^2/2 ≤ E := by
  rw [lt_iff_le_and_ne,and_iff_right (density_nonneg (Ioo_subset_Icc_self ha)),ne_comm,
    Ne,restored_iff ha]
  push Not
  rfl


end
end Theory.KitaevCut.Unpin
