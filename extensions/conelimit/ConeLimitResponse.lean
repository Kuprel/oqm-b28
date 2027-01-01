import ConeLimitFluct

/-!
# A negative inverse-charge form on rings of sufficiently large energy
-/

set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Theory.KitaevPauli.Ring.ConeLimit
open InverseCone ConeWeights ConeSquare KitaevCut UnsolvedTargets
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology MatrixOrder
noncomputable section

variable {n N : ℕ} {a b c t α β : ℝ}

theorem size_bsum (u : Vec n) : nsq (bsum (n+3) *ᵥ u) = ((n+3:ℕ):ℝ) * nsq u := by
  have e := nsq_mulVec (bsum_herm (L := n+3)) u
  rw [bsum_sq,smul_mulVec,one_mulVec,dotProduct_smul,nsq_star,smul_eq_mul] at e
  exact_mod_cast e.symm

theorem response_small (he : 10^10 ≤ 2 * ringE (5/11) n) (u : Vec n) :
    10^10 * nsq (response (5/11) u) ≤ ((n+3:ℕ):ℝ) * nsq u := by
  have e := energy_bound (5/11) (response (5/11) u)
  rw [response_eq (by constructor <;> norm_num),size_bsum] at e
  refine le_trans ?_ e
  exact mul_le_mul_of_nonneg_right he (size_nonneg _)

theorem difference (u : Vec n) :
    charge (n+3) (5/11) *ᵥ u - ((1/11:ℝ):ℂ) • (bsum (n+3) *ᵥ u) =
      ((10/11:ℝ):ℂ) • (charge (n+3) (1/2) *ᵥ u) := by
  have h := congrArg (fun Q => Q *ᵥ u) (transform (5/11) (1/2) n)
  simp only [smul_mulVec,add_mulVec] at h
  calc
    _ = (2:ℂ) • (((1/2:ℝ):ℂ) • (charge (n+3) (5/11) *ᵥ u)) -
        ((1/11:ℝ):ℂ) • (bsum (n+3) *ᵥ u) := by push_cast;module
    _ = _ := by rw [h]; push_cast; module

theorem response_mix (u : Vec n) :
    (star (response (5/11) u) ⬝ᵥ (hamiltonian (n+3) (5/11) *ᵥ u)).re =
      (star (bsum (n+3) *ᵥ u) ⬝ᵥ (charge (n+3) (5/11) *ᵥ u)).re / 2 := by
  let Q := charge (n+3) (5/11)
  have h : star (response (5/11) u) ᵥ* Q = star (bsum (n+3) *ᵥ u) := by
    rw [← response_eq (show (5/11:ℝ) ∈ Ioo 0 (1/2:ℝ) by constructor <;> norm_num) u,
      star_mulVec,charge_herm (by omega)]
  rw [hamiltonian,pow_two,smul_mulVec,dotProduct_smul,← mulVec_mulVec,
    dotProduct_mulVec,h]
  simp [div_eq_mul_inv,mul_comm (2:ℝ)⁻¹]

theorem response_energy (u : Vec n) :
    (100/121) * nsq (charge (n+3) (1/2) *ᵥ u) =
      nsq (charge (n+3) (5/11) *ᵥ u) -
        (4/11) * (star (response (5/11) u) ⬝ᵥ (hamiltonian (n+3) (5/11) *ᵥ u)).re +
        (1/121) * (((n+3:ℕ):ℝ) * nsq u) := by
  have e := size_sub_smul (bsum (n+3) *ᵥ u) (charge (n+3) (5/11) *ᵥ u) (1/11)
  rw [difference,nsq_smul,Complex.norm_real,Real.norm_eq_abs,sq_abs,size_bsum] at e
  rw [response_mix]
  linarith only [e]

end
end Theory.KitaevPauli.Ring.ConeLimit
