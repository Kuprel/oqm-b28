import RenewalReaderCore

/-!
# Equality by intertwiners

A common finite state space maps to the two machines, commuting with
both transitions. It suffices that the observations on this space
agree. No cutoff in the word length is used.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends.Automata
open Matrix Galerkin Transfer
noncomputable section

variable {f g : Series}

structure Witness (a : Rep f) (b : Rep g) where
  source : Reader
  z : source.E
  p : source.E →ₗ[ℝ] a.A.E
  q : source.E →ₗ[ℝ] b.A.E
  first : p z = a.z
  second : q z = b.z
  stepP (c : Bool) : (a.A.step c).comp p = p.comp (source.step c)
  stepQ (c : Bool) : (b.A.step c).comp q = q.comp (source.step c)
  output : a.A.obs.comp p = b.A.obs.comp q

theorem Witness.sound {a : Rep f} {b : Rep g} (t : Witness a b) : f = g := by
  have h (x : t.source.E) (w : Word) :
      a.A.read (t.p x) w = b.A.read (t.q x) w := by
    induction w generalizing x with
    | nil => exact DFunLike.congr_fun t.output x
    | cons c w ih =>
      change a.A.read ((a.A.step c).comp t.p x) w = b.A.read ((b.A.step c).comp t.q x) w
      rw [t.stepP,t.stepQ]
      exact ih _
  simpa only [t.first,t.second,a.spec,b.spec] using funext (h t.z)

def Compared (f g : Series) := ∃ (a : Rep f) (b : Rep g), Nonempty (Witness a b)

theorem Compared.sound (h : Compared f g) : f = g := by
  obtain ⟨_,_,⟨t⟩⟩ := h
  exact t.sound

end
end Theory.KitaevCut.Renewal.Ends.Automata
