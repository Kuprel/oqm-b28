import RenewalReaderWeights

/-!
# Dual transitions read the reversed series
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends.Automata
open Matrix Galerkin Transfer
noncomputable section

namespace Rep
variable {f : Series}

def mirror (a : Rep f) : Rep (reflected f) := by
  let A : Reader :=
    { E := Module.Dual ℝ a.A.E
      step := fun c => (a.A.step c).dualMap
      obs := Module.Dual.eval ℝ a.A.E a.z }
  let F (h : Module.Dual ℝ a.A.E) (w : Word) := h (a.A.walk a.z w.reverse)
  have ht (c : Bool) (h : A.E) : tailAt c (F h) = F (A.step c h) := by
    funext w
    simp only [tailAt,F,List.reverse_cons,Reader.walk_snoc]
    rfl
  exact ⟨A,a.A.obs,(A.identifies F (fun _ => rfl) ht _).trans (congrArg reflected a.spec)⟩

def last (a : Rep f) (c : Bool) : Rep (fromRight c f) :=
  ((a.mirror.tail c).mirror).rewrite (by funext w; simp [reflected,tailAt,fromRight])

def endBit (a : Rep f) : Rep (endOne f) :=
  ((a.last true).product (word [true])).rewrite (end_projection f).symm

def upper (a : Rep f) : Rep (highEnd f) := a.endBit.combine (unit.scale (f []))
def lower (a : Rep f) : Rep (lowEnd f) := a.minus a.upper

def flip (a : Rep f) : Rep (toggle f) :=
  (((a.tail true).prepend false).combine ((a.tail false).prepend true)).rewrite (by
    funext w
    cases w with
    | nil => simp
    | cons c w => cases c <;> simp [put,tailAt,toggle])

end Rep

end
end Theory.KitaevCut.Renewal.Ends.Automata
