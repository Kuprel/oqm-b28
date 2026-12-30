import RenewalReaderWitness

/-!
# Existence of a common comparison space

The subspace of pairs with equal series is invariant under both
transitions. Restricting the direct sum to this space proves that
the finite comparison test is complete.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends.Automata
open Matrix Galerkin Transfer
noncomputable section

variable {f g : Series}

theorem has_witness (a : Rep f) (b : Rep g) : Nonempty (Witness a b) ↔ f = g := by
  constructor
  · rintro ⟨t⟩
    exact t.sound
  intro h
  let X := (a.A.read.coprod (-b.A.read)).ker
  have hs (z : a.A.E × b.A.E) : z ∈ X ↔ a.A.read z.1 = b.A.read z.2 := by
    unfold X
    rw [LinearMap.mem_ker]
    change a.A.read z.1 + -b.A.read z.2 = 0 ↔ _
    rw [← sub_eq_add_neg,sub_eq_zero]
  have hv (c : Bool) (z : a.A.E × b.A.E) (hz : z ∈ X) :
      ((a.A.step c).prodMap (b.A.step c)) z ∈ X :=
    (hs _).mpr (congrArg (tailAt c) ((hs z).mp hz))
  let A : Reader :=
    { E := X
      step := fun c => ((a.A.step c).prodMap (b.A.step c)).restrict (hv c)
      obs := 0 }
  have hz : (a.z,b.z) ∈ X := (hs _).mpr (a.spec.trans (h.trans b.spec.symm))
  let p := (LinearMap.fst ℝ a.A.E b.A.E).domRestrict X
  let q := (LinearMap.snd ℝ a.A.E b.A.E).domRestrict X
  refine ⟨⟨A,⟨(a.z,b.z),hz⟩,p,q,rfl,rfl,fun _ => rfl,fun _ => rfl,?_⟩⟩
  apply LinearMap.ext
  intro z
  exact congrFun ((hs _).mp z.property) []

end
end Theory.KitaevCut.Renewal.Ends.Automata
