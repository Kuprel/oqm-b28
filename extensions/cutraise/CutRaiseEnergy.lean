import CutRaiseComparison

/-!
# Relating a single signed eigenvalue to the bulk density
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevCut.Raising
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization PackedCut Barrier CutBits
noncomputable section

variable {n k c : ℕ} {u v : Cube n → ℝ} {s t a b : ℝ}
variable {w y z : Cube n → ℤ} {p h m : ℤ}

open KitaevPauli KitaevBlock
open scoped ComplexOrder

theorem trial {α : ℝ} (ht : 0 < t) (hr : 1-α = α*(1+t)) (hu : Good (D t n) u s) :
    cutE α (n+1) ≤ α^2/2 * (3 * (s^2+2)) := by
  have st := site ht n
  have hi : q (A t n) u ≤ 3 * (s^2+2) := by
    rw [q,A,add_mulVec,add_mulVec]
    refine (dot_add3 _ _ _).trans ?_
    rw [hu.eig,dotProduct_smul,smul_dotProduct,unit_image st.tsym st.tsq,
      unit_image (L_symm n) (L_sq n),hu.unit,smul_eq_mul,smul_eq_mul]
    exact le_of_eq (by ring)
  have estimate := (cut_bottom n α).1.dotProduct_mulVec_nonneg (KitaevCut.cast n u)
  rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, nsq_star,
    energy, smul_mulVec, dotProduct_smul, nsq_mulVec (block_herm _ _), smul_eq_mul, smul_eq_mul,
    block_link hr, nsq_smul, nsq_cast, nsq_cast, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    mul_pow, pow_two (sgn _), sgn_sq, one_mul,hu.unit] at estimate
  have r := (Complex.le_def.mp estimate).1
  simp [pow_two] at r
  unfold q at hi
  linarith only [r,mul_le_mul_of_nonneg_left hi (sq_nonneg α)]

theorem bulk_bound (ht : 0 < t) (hu : Good (D t n) u s) :
    ((n:ℝ)+1) * bulk t ≤ s^2+1 := by
  let α := 1/(2+t)
  have hc : α ∈ Icc (0:ℝ) (1/2) :=
    ⟨by unfold α;positivity,(div_le_iff₀ (by positivity : 0 < 2+t)).mpr (by linarith)⟩
  have ha : α^2 ≤ 1/4 := by nlinarith [hc.1,hc.2]
  have he := (cut_bounds hc (n := n+1) (by omega)).2
  have hv := trial (α := α) ht (by unfold α;field_simp;ring) hu
  push_cast at he
  change ((n:ℝ)+1) * densityE α ≤ _
  linarith only [he,hv,ha,mul_le_mul_of_nonneg_right ha (sq_nonneg s),sq_nonneg s]

end
end Theory.KitaevCut.Raising
