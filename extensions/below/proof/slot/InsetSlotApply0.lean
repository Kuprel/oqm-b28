import InsetSlotPass0
import InsetSlotGrid

set_option autoImplicit false
namespace Theory.KitaevCut.Inset.Machine.Iron.Plans
open Ends.Line

theorem span0 (c : Slot.Center) (hc : c.Fit (Light.l0.basis 26) (Shell.r0.basis 38)) :
    ∃ a : Fin 525 → ℝ, c = assemble a plan0.triples :=
  pass0.span (by decide +kernel) (by decide +kernel) c hc

end Theory.KitaevCut.Inset.Machine.Iron.Plans
