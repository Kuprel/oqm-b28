import InsetStrictGainImplications
import InsetStrictGainAllL00
import InsetStrictGainAllL10
import InsetStrictGainAllR00
import InsetStrictGainAllR01
import InsetStrictGainAllR10
import InsetStrictGainAllR11
import InsetStrictGainAllMapL00
import InsetStrictGainAllMapL10
import InsetStrictGainAllMapR00
import InsetStrictGainAllMapR01
import InsetStrictGainAllMapR10
import InsetStrictGainAllMapR11

/-!
# The two changes are bounded without assumptions

The resulting implication for the first zero still needs both boundary
certificates at the specified 83-state models.
-/
set_option autoImplicit false
namespace Theory.KitaevCut.Inset.Machine.StrictGain
open Ends.Automata Machine.Dyadic KitaevLimit Set
noncomputable section

theorem at_lower :
    SmallChange (12766/100000) 1.01175 StrictPoint.low.K strictStart V0 :=
  change0 ⟨allL00,allMapL00⟩ ⟨allR00,allMapR00⟩ ⟨allR01,allMapR01⟩

theorem at_upper :
    SmallChange (12766/100000) 1.0125 StrictPoint.high.K strictStart V1 :=
  change1 ⟨allL10,allMapL10⟩ ⟨allR10,allMapR10⟩ ⟨allR11,allMapR11⟩

theorem changes : Changes := ⟨at_lower,at_upper⟩

end
end Theory.KitaevCut.Inset.Machine.StrictGain
