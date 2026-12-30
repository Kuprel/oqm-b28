import InsetMinorBox

/-!
# Substituting the exact crossing matrix

First multiply the perturbation by the source. The two cross terms use
the checked bound on the second product. Only the term quadratic in
the perturbation needs an entry bound on the target Gram.
-/
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1500000
namespace Theory.KitaevCut.Inset.Machine.Minor
open Matrix
noncomputable section

variable {v : ListData} {K : Matrix Y X ℝ}

theorem Accepted.nearKE (h : Accepted v) (hk : Box (K-v.delta) (1/2^115)) :
    Box (K * v.source - v.first) (1/2^75) := by
  have e := (hk.product (show Box v.source (2^30) from h.maxE)).plus
    (show Box (v.delta*v.source-v.first) (1/2^111) from h.nearE)
  rw [Matrix.sub_mul,sub_add_sub_cancel] at e
  exact e.weaken (by norm_num [X])

theorem Accepted.maxFT (h : Accepted v) : Box (v.target * v.first) 1025 := by
  have e := (show Box (v.target*v.first-v.second) (1/2^111) from h.nearF).plus
    (show Box v.second 1024 from h.maxW)
  rw [sub_add_cancel] at e
  exact e.weaken (by norm_num)

theorem gain_expansion {I J : Type} [Fintype J] (U T W : Matrix J I ℝ)
    (F : Matrix J J ℝ) (hf : Fᵀ=F) :
    Uᵀ*(F*U) - Tᵀ*W =
      Tᵀ * (F*T-W) + (U-T)ᵀ * (F*T) + (F*T)ᵀ * (U-T) + (U-T)ᵀ * F * (U-T) := by
  simp only [transpose_mul,hf,transpose_sub,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
  abel

theorem Accepted.transfer (h : Accepted v) (hk : Box (K-v.delta) (1/2^115)) :
    Box ((K * v.source)ᵀ * (v.target * (K * v.source)) - v.firstᵀ * v.second)
      (1/2^54) := by
  rw [gain_expansion _ _ _ _ h.symF]
  have hr := h.nearKE hk
  have h₁ := (show Box v.first 4 from h.maxT).flip.product
    (show Box (v.target*v.first-v.second) (1/2^111) from h.nearF)
  have h₂ := hr.flip.product h.maxFT
  have h₃ := h.maxFT.flip.product hr
  have h₄ := (hr.flip.product (show Box v.target (2^30) from h.maxF)).product hr
  exact (((h₁.plus h₂).plus h₃).plus h₄).weaken (by norm_num [Y])

def gain (v : ListData) (K : Matrix Y X ℝ) : Matrix X X ℝ :=
  (0.05:ℝ)^2 • v.source - (K * v.source)ᵀ * (v.target * (K * v.source))

theorem Accepted.positive (h : Accepted v) (hk : Box (K-v.delta) (1/2^115)) :
    (gain v K).PosDef := by
  have hq := (show Box (residue v) (1/2^50) from h.nearC).minus (h.transfer hk)
  rw [show residue v - ((K * v.source)ᵀ * (v.target * (K * v.source)) - v.firstᵀ * v.second) =
      gain v K - v.factorᵀ * v.factor - (1/2^35:ℝ) • 1 by unfold residue gain; abel] at hq
  have hs : (gain v K - v.factorᵀ * v.factor)ᵀ = gain v K - v.factorᵀ * v.factor := by
    simp only [gain,transpose_sub,transpose_mul,transpose_smul,transpose_transpose,
      h.symE,h.symF,Matrix.mul_assoc]
  have p := Box.strict hs hq (by positivity) (by norm_num [X])
  have z : (v.factorᵀ * v.factor).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self v.factor
  simpa only [sub_add_cancel] using p.add_posSemidef z

end
end Theory.KitaevCut.Inset.Machine.Minor
