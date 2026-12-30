import InsetLightPort
import InsetLightLoad
import InsetLightMass
import InsetLightCap
import InsetLightLarge
import InsetLightSmall

set_option autoImplicit false
set_option maxRecDepth 120000
set_option maxHeartbeats 0
set_option exponentiation.threshold 4096
namespace Theory.KitaevCut.Inset.Machine.Light
open Shell

open Machine.Odd
theorem correct : Correct 26 l1 pieces :=
  ⟨checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,checked8,checked9,checked10,checked11⟩

end Theory.KitaevCut.Inset.Machine.Light
