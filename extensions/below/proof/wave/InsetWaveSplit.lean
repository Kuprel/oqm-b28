import InsetWaveInk
import InsetWaveExtra
import InsetWaveLinear

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6200
set_option exponentiation.threshold 1024
namespace Theory.KitaevCut.Inset.Machine.Iron.Rotor
open Matrix Guard StrictRun Coef Ends
noncomputable section


open Galerkin Transfer
variable {a : Rotor} {n m : ℕ} {u : Series} {k : ℕ}

def bits (a : Rotor) (n m : ℕ) (i : Keys m) : Substitution :=
  ⟨1, a.ink n ((layout m).val i),a.E m i⟩

def terms (a : Rotor) (n m : ℕ) (j : Fin 5) : Substitution :=
  ⟨1,a.ink n (83+j.val),a.field m j⟩

theorem away (d : Bool) (i : S) (u : Series) :
    (a.bits n m (mid i)).applyTo d u = 0 := by
  cases d <;> simp [bits,Substitution.applyTo,ink_mid,peel_zero]

theorem side_decomp (d : Bool) :
    sideSum (a.bits n m) d u = sideSum (a.terms n m) d u +
      ∑ i : Fin m, (a.bits n m (.inr i)).applyTo d u := by
  rw [sideSum,Fintype.sum_sum_type,Fintype.sum_sum_type]
  change ((∑ i : S, (a.bits n m (mid i)).applyTo d u) + sideSum (a.terms n m) d u) + _ = _
  simp only [away,Finset.sum_const_zero,zero_add]

theorem all_terms (d : Bool) :
    sideSum (a.terms n m) d u =
      (Substitution.mk 1 (a.ink n 83) (a.field m 0)).applyTo d u +
      ((Substitution.mk 1 (a.ink n 84) (a.field m 1)).applyTo d u +
      ((Substitution.mk 1 (a.ink n 85) (a.field m 2)).applyTo d u +
      ((Substitution.mk 1 (a.ink n 86) (a.field m 3)).applyTo d u +
      (Substitution.mk 1 (a.ink n 87) (a.field m 4)).applyTo d u))) := by
  simp only [sideSum,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  rfl

theorem join_total {I : Type} [Fintype I] (f : Series) (g : I → Series) :
    f ⋆ᵣ (∑ i, g i) = ∑ i, f ⋆ᵣ g i :=
  map_sum (joinLeft f) g _

theorem shift_terms (h : a.Visible n) (hl : a.left = true) (hu : Stops k u) :
    (∑ i : Fin n, (a.bits n n (.inr i)).applyTo false u) =
    (-fee.val) • (∑ ij : Fin n × Fin n, a.s.weighted n ij.2 ij.1 •
      ((a.s.basis n).col true ij.1 ⋆ᵣ peel false ((a.s.basis n).col true ij.2) u)) := by
  simp only [bits,add_index,Substitution.applyTo,Bool.false_eq_true,ite_false,one_mul,
    ink_extra,h.extra hl,peel_total hu,peel_scale_one,join_total,Inset.mul_smul,
    Fintype.sum_prod_type,Finset.smul_sum,smul_smul]

end
end Theory.KitaevCut.Inset.Machine.Iron.Rotor
