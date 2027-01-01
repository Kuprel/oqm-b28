import ConeWeightsPolynomial

/-!
# Using the coefficient comparison for a physical inverse charge
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevPauli.Ring.ConeWeights
open InverseCone KitaevCut UnsolvedTargets
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology MatrixOrder
noncomputable section

variable {m n i j k N r s : ℕ} {a b t c p q K h z x y w d M θ α β δ η ε L : ℝ} {l : ℕ}

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {A : Matrix ι ι ℝ} {C : ℕ → Matrix ι ι ℝ} {d : ℕ → ℝ}

variable {label : Bits (n+3) → ι}

/-- The only charge entries to check are at the solvable endpoint. -/
def Represents (label : Bits (n+3) → ι) (A : Matrix ι ι ℝ) : Prop :=
  ∀ v : ι → ℝ, (((n:ℝ)+3 : ℝ) : ℂ) • (charge (n+3) (1/2) *ᵥ lift label v) =
    bsum (n+3) *ᵥ lift label (A *ᵥ v)

omit [DecidableEq ι] in
theorem endpoint (n : ℕ) (hz : 2*β*z = (n:ℝ)+3) :
    (z:ℂ) • charge (n+3) β =
      (((n:ℝ)+3 : ℝ) : ℂ) • charge (n+3) (1/2) +
      ((z-((n:ℝ)+3):ℝ):ℂ) • bsum (n+3) := by
  have e := congrArg (fun X : Register (n+3) => ((2*z:ℝ):ℂ) • X)
    (transform β (1/2) n)
  simp only [smul_add,smul_smul,← Complex.ofReal_mul] at e
  rw [show 2*z*(1/2)=z by ring,show 2*z*β=(n:ℝ)+3 by linarith only [hz],
    show 2*z*(1/2-β)=z-((n:ℝ)+3) by linarith only [hz]] at e
  exact e

theorem apply_pencil (hA : Represents label A) (hz : 2*β*z = (n:ℝ)+3)
    (v : ι → ℝ) :
    (z:ℂ) • (charge (n+3) β *ᵥ lift label v) =
      bsum (n+3) *ᵥ lift label ((A + (z-((n:ℝ)+3)) • 1) *ᵥ v) := by
  rw [← smul_mulVec,endpoint n hz,add_mulVec,smul_mulVec,smul_mulVec,hA,add_mulVec,
    smul_mulVec,one_mulVec,lift_add,lift_scale,mulVec_add,mulVec_smul]

theorem numerator_response (hA : Represents label A) (hC : Recurs A C d m)
    (hb : β ∈ Ioo (0:ℝ) (1/2)) (hz : 2*β*z = (n:ℝ)+3) (v : ι → ℝ) :
    (z:ℂ) • lift label (num C m (z-((n:ℝ)+3)) *ᵥ v) =
      (den d m (z-((n:ℝ)+3)):ℂ) • response β (lift label v) := by
  apply mulVec_injective_iff_isUnit.mpr (invertible_charge hb n)
  rw [mulVec_smul,mulVec_smul,response_eq hb,apply_pencil hA hz,mulVec_mulVec,
    hC.identity,smul_mulVec,one_mulVec,lift_scale,mulVec_smul]

theorem form_nonneg (hA : Represents label A) (hC : Recurs A C d m)
    (hD : ∀ j < m, Dominates (mass label) (C j)) (hb : β ∈ Ioo (0:ℝ) (1/2))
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
  exact mul_nonneg (by unfold z; positivity) (num_nonneg hD hv ht.le)

end
end Theory.KitaevPauli.Ring.ConeWeights
