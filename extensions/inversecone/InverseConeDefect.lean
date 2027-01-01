import InverseConeCharge

/-!
# The same positive vector tests all later couplings
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevPauli.Ring.InverseCone
open KitaevCut UnsolvedTargets
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology MatrixOrder
noncomputable section

variable {m n i j k N r s : ℕ} {a b t c p q K h z x y w d M θ α β δ η ε L : ℝ} {l : ℕ}

variable {u v : Vec n}

def defect (α β : ℝ) (u : Vec n) : Vec n :=
  (α : ℂ) • u + ((β-α : ℝ) : ℂ) • response β u

theorem transform (α β : ℝ) (n : ℕ) :
    (β : ℂ) • charge (n+3) α =
    (α : ℂ) • charge (n+3) β + ((β-α : ℝ) : ℂ) • bsum (n+3) := by
  unfold charge bsum
  rw [Finset.smul_sum,Finset.smul_sum,Finset.smul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_sub,smul_add,smul_add,smul_smul,smul_smul,smul_smul,smul_smul]
  module

theorem transport (hβ : β ∈ Ioo (0:ℝ) (1/2)) (α : ℝ) (u : Vec n) :
    charge (n+3) β *ᵥ defect α β u = (β : ℂ) • (charge (n+3) α *ᵥ u) := by
  rw [defect,mulVec_add,mulVec_smul,mulVec_smul,response_eq hβ,← smul_mulVec,
    ← smul_mulVec,← add_mulVec,← transform,smul_mulVec]

theorem defect_bound (hβ : β ∈ Ioo (0:ℝ) (1/2))
    (hu : nsq (charge (n+3) α *ᵥ u) = 2 * ringE α n * nsq u) :
    ringE β n * nsq (defect α β u) ≤ β^2 * ringE α n * nsq u := by
  have h := energy_bound β (defect α β u)
  rw [transport hβ,nsq_smul,Complex.norm_real,Real.norm_eq_abs,sq_abs,hu] at h
  linarith only [h]

theorem defect_inner (α β : ℝ) (u : Vec n) :
    (star u ⬝ᵥ defect α β u).re = α * nsq u + (β-α) * form β u := by
  rw [defect,dotProduct_add,dotProduct_smul,dotProduct_smul,nsq_star,
    smul_eq_mul,smul_eq_mul,form]
  simp

theorem size_sub_smul (u v : Vec n) (c : ℝ) :
    nsq (v - (c:ℂ) • u) = nsq v - 2*c*(star u ⬝ᵥ v).re + c^2 * nsq u := by
  have e := congrArg Complex.re (nsq_star (v - (c:ℂ) • u))
  rw [star_sub,sub_dotProduct,dotProduct_sub,dotProduct_sub,star_smul,
    smul_dotProduct,smul_dotProduct,dotProduct_smul,dotProduct_smul,
    nsq_star,nsq_star,star_dotProduct v u] at e
  simp only [smul_eq_mul,Complex.star_def,Complex.conj_ofReal,Complex.ofReal_re,
    Complex.sub_re,Complex.mul_re,Complex.ofReal_im,Complex.conj_re,zero_mul,
    mul_zero,sub_zero] at e
  linarith only [e]

theorem defect_lower (h : 0 ≤ c) (hu : c * nsq u ≤ α * nsq u + (β-α) * form β u) :
    c^2 * nsq u ≤ nsq (defect α β u) := by
  have e := size_nonneg (defect α β u - (c:ℂ) • u)
  rw [size_sub_smul,defect_inner] at e
  linarith only [e,mul_le_mul_of_nonneg_left hu h]

end
end Theory.KitaevPauli.Ring.InverseCone
