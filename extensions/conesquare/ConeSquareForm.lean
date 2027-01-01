import ConeSquareReject
import ConeWeightsStencil

/-!
# Polynomial bounds with retained squares
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevPauli.Ring.ConeSquare
open InverseCone ConeWeights KitaevCut UnsolvedTargets
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology MatrixOrder
noncomputable section

variable {ι : Type} [Fintype ι] {A : Matrix ι ι ℝ} {r v : ι → ℝ}
variable {n m k : ℕ} {b t α β p : ℝ}

variable {C : ℕ → Matrix ι ι ℝ} {d : ℕ → ℝ} {label : Bits (n+3) → ι}

theorem num_fit {r v : ι → ℝ} (h : ∀ j < m, Fits r (C j))
    (hv : ∀ i, 0 ≤ v i) (ht : 0 ≤ t) :
    0 ≤ ∑ i, r i * v i * (num C m t *ᵥ v) i := by
  simp only [num,sum_mulVec,smul_mulVec,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun j hj => ?_
  have g := mul_nonneg (pow_nonneg ht j) ((h j (Finset.mem_range.mp hj)).nonneg hv)
  rw [Finset.mul_sum] at g
  simpa only [mul_left_comm] using g

variable [DecidableEq ι]

theorem form_fit (hA : Represents label A) (hC : Recurs A C d m)
    (hD : ∀ j < m, Fits (mass label) (C j)) (hb : β ∈ Ioo (0:ℝ) (1/2))
    {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) : 0 ≤ form β (lift label v) := by
  let z := ((n:ℝ)+3)/(2*β)
  have hβ := hb.1
  have hz : 2*β*z = (n:ℝ)+3 := mul_div_cancel₀ _ (by positivity)
  have ht : 0 < z-((n:ℝ)+3) := by
    apply sub_pos.mpr
    refine (lt_div_iff₀ (by positivity : 0 < 2*β)).mpr ?_
    nlinarith only [mul_pos (by positivity : 0 < (n:ℝ)+3)
      (sub_pos.mpr hb.2)]
  have e := congrArg (fun y => (star (lift label v) ⬝ᵥ y).re) (numerator_response hA hC hb hz v)
  simp only [dotProduct_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,lift_pair] at e
  apply nonneg_of_mul_nonneg_right _ (hC.den_pos ht)
  rw [form,← e]
  exact mul_nonneg (by unfold z; positivity) (num_fit hD hv ht.le)

end
end Theory.KitaevPauli.Ring.ConeSquare
