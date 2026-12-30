import SurfaceCertificate

/-!
# A single open chain above the boundary allowance forces positive density
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Theory.KitaevBlock.Surface
open Matrix ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev KitaevBound KitaevLimit
open Qubit (σx σz)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {n : ℕ} {α : ℝ}

open KitaevPauli Set

theorem admissible_scale {A : Register (n+1)} (h : Admissible A) (r : ℝ) :
    Admissible (r • A) := by
  constructor
  · rw [conjTranspose_smul,star_trivial,h.herm]
  · rw [mul_smul_comm,h.anti,smul_neg,smul_mul_assoc]
  · rw [mul_smul_comm,h.incoming,smul_neg,smul_mul_assoc]
  · rw [mul_smul_comm,h.outgoing,smul_neg,smul_mul_assoc]

theorem positive_of_margin {A : Register (n+1)} {B : Register n} {μ : ℝ}
    (ha : α ∈ Icc 0 (1/2 : ℝ)) (hA : Admissible A) (hB : Bᴴ = B) (hm : 0 < μ)
    (low : (2:ℝ) • (μ • (1 : Register (n+1))) ≤
      bracket (block n α) A + (2:ℝ) • (back B 1 - front 1 B)) :
    0 < densityE α := by
  have h := smul_le_smul_of_nonneg_left low (inv_pos.mpr hm).le
  rw [smul_comm μ⁻¹ (2:ℝ),inv_smul_smul₀ hm.ne',smul_add,smul_comm μ⁻¹ (2:ℝ),
    smul_sub,← back_smul,← front_smul,bracket_swap,← bracket_scale,bracket_swap] at h
  have test : Test α (μ⁻¹ • A) (μ⁻¹ • B) := h
  exact test.positive ha (admissible_scale hA _) (by rw [conjTranspose_smul,star_trivial,hB])

theorem block_floor (n : ℕ) (α : ℝ) :
    (2*cutE α (n+1)) • (1 : Register (n+1)) ≤ block n α * block n α := by
  have h : cutE α (n+1) • (1 : Register (n+1)) ≤
      (1/2 : ℝ) • (block n α * block n α) := by
    rw [← sub_nonneg,nonneg_iff_posSemidef,← Complex.coe_smul,← Complex.coe_smul]
    push_cast
    exact (cut_bottom n α).1
  have hh := smul_le_smul_of_nonneg_left h (show (0:ℝ) ≤ 2 by norm_num)
  rwa [smul_smul,smul_smul,show 2*(1/2 : ℝ) = 1 by norm_num,one_smul] at hh

theorem cut_witness (ha : α ∈ Icc 0 (1/2 : ℝ))
    (h : α^2/2 < cutE α (n+3)) : 0 < densityE α := by
  obtain ⟨B,hB,hcert⟩ := certificate n α
  refine positive_of_margin (μ := 2*cutE α (n+3) - α^2) ha
    (core_ok (n+1) α) hB (by linarith) ?_
  rw [hcert,sub_smul]
  apply smul_le_smul_of_nonneg_left _ (by norm_num)
  refine sub_le_sub ?_ le_rfl
  have hh := front_mono (back_mono (block_floor (n+2) α))
  simpa only [inside,back_smul,front_smul,back_one,front_one] using hh

theorem cut_ceiling (ha : α ∈ Icc 0 (1/2 : ℝ)) (hz : densityE α = 0) (n : ℕ) :
    cutE α (n+3) ≤ α^2/2 :=
  le_of_not_gt (fun h => (cut_witness ha h).ne' hz)

end
end Theory.KitaevBlock.Surface
