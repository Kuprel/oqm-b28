import WalkGapVacua

/-!
# The gap for the ordinary walk in real coordinates
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevPauli.Ring.WalkGap
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Endpoint Forward
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y w d M θ : ℝ} {l : ℕ}

open scoped MatrixOrder Matrix.Norms.L2Operator
open KitaevStrict

theorem dressed_energy (v : Config n → ℝ) :
    star (dress v) ⬝ᵥ (JW.H (n+3) 0 *ᵥ dress v) =
    (((sites n * (v ⬝ᵥ v) - v ⬝ᵥ (kernel 0 n *ᵥ v))/2 : ℝ) : ℂ) := by
  have h := shift_dress (show (1/2:ℝ) ∈ Ioc (0:ℝ) (1/2) by constructor <;> norm_num) v
  have he : parameter (1/2) = 0 := by rw [parameter]; norm_num
  rw [shift,he,sub_mulVec,smul_mulVec,one_mulVec,sub_eq_iff_eq_add] at h
  rw [at_half,h,dotProduct_add,dotProduct_smul,dotProduct_smul,
    smul_eq_mul,smul_eq_mul,as_pair,as_pair,sites]
  push_cast
  ring

theorem projected_energy (hn : 512 < n+3) (v : Config n → ℝ) :
    star (dress v) ⬝ᵥ (JW.P (n+3) *ᵥ dress v) =
    ((((∑ i, v i)^2 / (2:ℝ)^(n+2)) : ℝ) : ℂ) := by
  rw [half_projection hn,add_mulVec,smul_mulVec,outer_apply,empty_dress,zero_smul,zero_add,
    outer_apply,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,flat,as_pair,as_pair]
  simp only [dotProduct,one_mul,mul_one]
  push_cast
  ring

theorem ordinary_gap (hn : 512 < n+3) (v : Config n → ℝ) :
    v ⬝ᵥ (kernel 0 n *ᵥ v) ≤ sites n * (v ⬝ᵥ v) -
      ((v ⬝ᵥ v) - (∑ i, v i)^2 / (2:ℝ)^(n+2))/30 := by
  have h := (Matrix.le_iff.mp (JW.reference hn)).dotProduct_mulVec_nonneg (dress v)
  rw [sub_mulVec,dotProduct_sub,dressed_energy,smul_mulVec,dotProduct_smul,
    ← Complex.coe_smul,smul_eq_mul,sub_mulVec,one_mulVec,dotProduct_sub,as_pair,
    projected_energy hn,← Complex.ofReal_sub,← Complex.ofReal_mul,← Complex.ofReal_sub,
    Complex.nonneg_iff,Complex.ofReal_re] at h
  linarith only [h.1]

end
end Theory.KitaevPauli.Ring.WalkGap
