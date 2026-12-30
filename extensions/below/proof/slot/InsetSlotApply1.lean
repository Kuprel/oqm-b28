import InsetSlotPass1
import InsetSlotGrid

set_option autoImplicit false
namespace Theory.KitaevCut.Inset.Machine.Iron.Plans
open Ends.Line

theorem span1 (c : Slot.Center) (hc : c.Fit (Light.l1.basis 26) (Shell.r1.basis 38)) :
    ∃ a : Fin 525 → ℝ, c = assemble a plan1.triples :=
  pass1.span (by decide +kernel) (by decide +kernel) c hc

end Theory.KitaevCut.Inset.Machine.Iron.Plans
