import InsetGuardForm
import InsetSeedTests

/-!
# Contraction and absolute square summability for the fixed series
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Inset.Machine.Guard
open Matrix Defect Machine.Dyadic
noncomputable section

variable {s : Data} {n : ℕ} {V : Proposal}
variable (h : Accepted s n V) (e : ℝ) (p : Space n) (q : Column (Space n))

theorem Accepted.inverse (x : Coord n) :
    h.basis.equivFun.symm x = factor (base n V.fwd) x := by
  rw [Accepted.basis,Module.Basis.equivFun_ofEquivFun,LinearEquiv.symm_symm]
  rfl

theorem Accepted.single (i : Fin n) :
    h.basis.equivFun (h.basis i) = standard n i := by
  ext j
  rw [Module.Basis.equivFun_self,standard,Pi.basisFun_apply]
  simp [Pi.single_apply,eq_comm]

theorem Accepted.vector (i : Fin n) :
    h.basis i = factor (base n V.fwd) (standard n i) := by
  rw [← h.inverse,← h.single,LinearEquiv.symm_apply_apply]

theorem Accepted.move (t : Bool) (i : Fin n) :
    (model s e h.basis p q).T t (h.basis i) =
    factor (s.trans n t * base n V.fwd) (standard n i) := by
  change h.basis.equivFun.symm ((h.basis.equivFun (h.basis i)) ᵥ* s.trans n t) = _
  rw [h.inverse,h.single,act_mul]

theorem Accepted.stable :
    StableBasis (model s e h.basis p q) 1.0125 h.basis := by
  intro i j
  have ht := h.test i j
  simp only [entries,Matrix.of_apply,balance,LinearMap.sub_apply,LinearMap.add_apply,
    LinearMap.smul_apply,smul_eq_mul,energy,LinearMap.BilinForm.comp_apply] at ht
  simp only [drift,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.BilinForm.comp_apply,
    LinearMap.smul_apply,map_smul,smul_eq_mul,h.move]
  simp only [h.vector]
  simp only [sq,_root_.mul_add,mul_assoc] at ht
  exact ht

theorem Accepted.seed (pos : 0 < s.tally n) :
    (model s e h.basis p q).Seed e 1.0125 :=
  ⟨(same_initial (s.raw n e) h.basis.equivFun p q).trans (s.head_dot n e pos),
    ⟨_,same_signs (s.raw n e) h.basis.equivFun p q (s.parity n) (s.raw_symmetry n e)⟩,
    (h.stable e p q).contract⟩

include h in
theorem Accepted.weighted : Weighted 1.0125 (s.W n e) := by
  have hw := (h.stable e 0 0).contract.weighted
  rw [model,same_series] at hw
  exact hw

end
end Theory.KitaevCut.Inset.Machine.Guard
