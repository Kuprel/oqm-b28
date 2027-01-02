import TiltEnergy

/-! Finite normalized expectations on an open chain. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Theory.KitaevBlock.Bulk
open Matrix ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev KitaevBound KitaevLimit
open Qubit (σx σy σz)
open Surface _root_.Theory.KitaevBlock.Tilt Set Filter KitaevPauli
open scoped ComplexOrder Topology MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {n m d i : ℕ} {α t : ℝ}
structure State (k : ℕ) where
  eval : Register k →ₗ[ℝ] ℝ
  unit : eval 1 = 1
  positive : ∀ {A}, 0 ≤ A → 0 ≤ eval A
  adjoint : ∀ A, eval (Aᴴ) = eval A

namespace State

theorem mono (p : State n) {A B} (h : A ≤ B) : p.eval A ≤ p.eval B := by
  simpa only [map_sub,sub_nonneg] using p.positive (sub_nonneg.mpr h)

theorem upper (p : State n) {X : Register n} (h : Xᴴ = X) : p.eval X ≤ ‖X‖ := by
  simpa only [map_smul,p.unit,smul_eq_mul,mul_one] using p.mono (norm_upper h)

theorem size (p : State n) (X : Register n) : |p.eval X| ≤ ‖X + Xᴴ‖ / 2 := by
  have h : (X + Xᴴ)ᴴ = X + Xᴴ := by rw [conjTranspose_add,conjTranspose_conjTranspose,add_comm]
  have a := p.upper h
  have b := p.upper (show (-(X + Xᴴ))ᴴ = -(X + Xᴴ) by rw [conjTranspose_neg,h])
  rw [map_neg,norm_neg,map_add,p.adjoint] at b
  rw [map_add,p.adjoint] at a
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem mass_pos {u : Bits n → ℂ} (h : u ≠ 0) : 0 < (star u ⬝ᵥ u).re := by
  obtain ⟨hr,hi⟩ := Complex.nonneg_iff.mp (dotProduct_star_self_nonneg u)
  exact lt_of_le_of_ne hr fun r => h (dotProduct_star_self_eq_zero.mp
    (Complex.ext r.symm hi.symm))

def vector (u : Bits n → ℂ) (hu : u ≠ 0) : State n where
  eval := {
    toFun := fun M => (star u ⬝ᵥ M *ᵥ u).re / (star u ⬝ᵥ u).re
    map_add' := by
      intro A B
      rw [add_mulVec,dotProduct_add,Complex.add_re,add_div]
    map_smul' := by
      intro r A
      simp only [RingHom.id_apply,smul_mulVec,dotProduct_smul,Complex.smul_re,smul_eq_mul,
        mul_div_assoc]
  }
  unit := by
    change (star u ⬝ᵥ (1 : Register n) *ᵥ u).re / _ = _
    rw [one_mulVec,div_self (mass_pos hu).ne']
  positive := fun h => div_nonneg
    (Complex.nonneg_iff.mp ((nonneg_iff_posSemidef.mp h).dotProduct_mulVec_nonneg u)).1
    (mass_pos hu).le
  adjoint := by
    intro A
    change (star u ⬝ᵥ Aᴴ *ᵥ u).re / _ = (star u ⬝ᵥ A *ᵥ u).re / _
    rw [dotProduct_mulVec,← star_mulVec,star_dotProduct (A *ᵥ u),Complex.star_def,Complex.conj_re]

theorem minimum (n : ℕ) (α : ℝ) :
    ∃ p : State (n+1), p.eval (lineSq n α) = 2 * cutE α (n+1) := by
  obtain ⟨u,hu,h⟩ := (cut_bottom n α).2
  have he : lineSq n α *ᵥ u = (2 * (cutE α (n+1) : ℂ)) • u := by
    unfold energy at h
    rw [smul_mulVec] at h
    calc
      _ = (2 : ℂ) • ((1/2 : ℂ) • (lineSq n α *ᵥ u)) := by
        rw [smul_smul]; norm_num
      _ = _ := by rw [lineSq,h,smul_smul]
  refine ⟨vector u hu,?_⟩
  change (star u ⬝ᵥ lineSq n α *ᵥ u).re / _ = _
  rw [he,dotProduct_smul,smul_eq_mul,Complex.mul_re]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.re_ofNat,Complex.im_ofNat]
  apply (div_eq_iff (mass_pos hu).ne').mpr
  ring

end State

end
end Theory.KitaevBlock.Bulk
