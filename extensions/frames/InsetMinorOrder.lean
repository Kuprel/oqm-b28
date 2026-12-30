import InsetMinorTransport
import InsetCrossSmall

/-!
# Relabeling the parity sectors for the small Gram test
-/
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1500000
namespace Theory.KitaevCut.Inset.Machine.Minor
open Matrix Ends Galerkin Transfer
noncomputable section

variable {I J U V : Type} [Fintype I] [Fintype J] [Fintype U] [Fintype V]
variable [DecidableEq I] [DecidableEq J] [DecidableEq U] [DecidableEq V]
variable {k : Ends.Model I J} {v : ListData}

omit [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J] [DecidableEq U] [DecidableEq V] [Fintype U] [Fintype V] in
theorem restore (M : Matrix I J ℝ) (a : U ≃ I) (b : V ≃ J) :
    (M.submatrix a b).submatrix a.symm b.symm = M := by
  ext i j
  simp only [submatrix_apply,Equiv.apply_symm_apply]

theorem sectorPSD (hl : k.data.a.Stable) (hr : k.data.b.Stable) (d : k.Solves) (s : ℝ) :
    (k.sector d s).PosSemidef := by
  rw [Ends.Model.sector,← d.exact_gram hl hr (show (1:ℝ) ≠ 0 by norm_num)]
  apply Matrix.PosSemidef.submatrix
  exact Project.gram_psd (by norm_num)
    (covector_weight (hl.margin true) (hr.margin false) (by norm_num))

def Rounded (M : Matrix U U ℝ) (B : Matrix I I ℝ) (a : U ≃ I) :=
  Box (M - B.submatrix a a - (1/10^6:ℝ) • 1) (1/2^40)

omit [Fintype I] in
theorem Rounded.upper {M : Matrix U U ℝ} {B : Matrix I I ℝ} {a : U ≃ I}
    (t : Rounded M B a) (hM : Mᵀ = M) (hB : B.PosSemidef)
    (hu : Fintype.card U ≤ 512) :
    ((M.submatrix a.symm a.symm) - (B + (1/2000000:ℝ) • 1)).PosDef := by
  have sym : (M - B.submatrix a a - (1/2000000:ℝ) • 1)ᵀ =
      M - B.submatrix a a - (1/2000000:ℝ) • 1 := by
    simp only [transpose_sub,transpose_smul,transpose_one,hM,Project.flip (hB.submatrix a)]
  have p : (M - B.submatrix a a - (1/2000000:ℝ) • 1).PosDef := by
    apply Box.strict (b := 1/2000000) (a := 1/2^40) sym
    · rw [sub_sub,← add_smul,show (1/2000000:ℝ)+1/2000000=1/10^6 by norm_num]
      exact t
    · positivity
    · have h : (Fintype.card U : ℝ) ≤ 512 := by exact_mod_cast hu
      linarith only [h]
  have q := p.submatrix a.symm.injective
  simp only [submatrix_sub,Pi.sub_apply,restore,submatrix_smul,Pi.smul_apply,submatrix_one_equiv] at q
  rw [sub_sub] at q
  exact q

omit [Fintype I] in
theorem full {M B : Matrix I I ℝ} (hB : B.PosSemidef)
    (p : (M - (B + (1/2000000:ℝ) • 1)).PosDef) : M.PosDef ∧ (M-B).PosSemidef := by
  have q : ((1/2000000:ℝ) • (1 : Matrix I I ℝ)).PosSemidef :=
    (Matrix.PosDef.one.smul (by norm_num : (0:ℝ) < 1/2000000)).posSemidef
  constructor
  · simpa only [sub_add_cancel] using p.add_posSemidef (hB.add q)
  · rw [← sub_sub] at p
    simpa only [sub_add_cancel] using p.posSemidef.add q

end
end Theory.KitaevCut.Inset.Machine.Minor
