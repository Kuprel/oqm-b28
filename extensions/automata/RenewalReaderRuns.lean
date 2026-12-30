import RenewalReaderBlend

/-!
# Model series and the change of auxiliary coefficients

The two infinite runs use the same transitions as the original model.
The representation of the difference may have a separate state space.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends.Automata
open Matrix Galerkin Transfer
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {e r K : ℝ} {V W : Series}

def fromModel (M : Machine.Model E) (v : E) (l : Machine.Column E) : Rep (M.read v l) where
  A := { E := E, step := M.T, obs := l }
  z := v
  spec := rfl

def main (M : Machine.Model E) : Rep M.W := fromModel M M.a M.b

structure Runs (V : Series) where
  start : Rep V
  left : Rep (leftRun V)
  backSum : Rep (run Renewal.back V)

namespace Runs

def right (a : Runs V) (e : ℝ) : Rep (rightRun e V) :=
  (a.start.upper.scale 2).combine (a.backSum.scale e)

def read {M : Machine.Model E} (hr : 1 < r) (hs : M.Stable r) (he : M.Ends) : Runs M.W :=
  ⟨main M,(fromModel M M.p M.b).rewrite (Machine.Model.left_sum hr hs he).symm,
    (fromModel M M.a M.q).rewrite (Machine.Model.right_sum hr hs he).symm⟩

def contract {M : Machine.Model E} (hr : 1 < r) (hc : M.Contraction r)
    (he : M.Ends) : Runs M.W :=
  read hr (by obtain ⟨_,_,h,hc⟩ := hc; exact Machine.Model.stable h hc) he

end Runs

def SmallChange (e r K : ℝ) (W V : Series) :=
  ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F)
    (_ : FiniteDimensional ℝ F) (M : Machine.Model F),
    Compared M.W (W - V) ∧ Tree.Gains M e r K

theorem SmallChange.sound (hc : SmallChange e r K W V) : Tree.Difference e r K W V := by
  obtain ⟨F,u,x,t,M,h,g⟩ := hc
  exact ⟨F,u,x,t,M,h.sound,g⟩

theorem change_of_test {M : Machine.Model E} (g : Tree.Gains M e r K)
    (a : Rep W) (b : Rep V) (h : Nonempty (Witness (main M) (a.minus b))) :
    SmallChange e r K W V :=
  ⟨E,inferInstance,inferInstance,inferInstance,M,⟨main M,a.minus b,h⟩,g⟩

end
end Theory.KitaevCut.Renewal.Ends.Automata
