import InsetGainImplications
import InsetStoreComplete
import InsetGainAllL00
import InsetGainAllL10
import InsetGainAllR00
import InsetGainAllR01
import InsetGainAllR10
import InsetGainAllR11
import InsetGainAllMapL00
import InsetGainAllMapL10
import InsetGainAllMapR00
import InsetGainAllMapR01
import InsetGainAllMapR10
import InsetGainAllMapR11

/-!
# The two changes are bounded without assumptions

The resulting implication for the first zero still needs both boundary
certificates at the specified 83-state models.
-/
set_option autoImplicit false
namespace Theory.KitaevCut.Inset.Machine.Gain
open Ends.Automata Machine.Dyadic KitaevLimit Set
noncomputable section

theorem at_lower :
    SmallChange (12943/100000) 1.01175 WindowPoint.low.K start₁ V0 :=
  change0 ⟨allL00,allMapL00⟩ ⟨allR00,allMapR00⟩ ⟨allR01,allMapR01⟩

theorem at_upper :
    SmallChange (12943/100000) 1.0125 WindowPoint.high.K start₁ V1 :=
  change1 ⟨allL10,allMapL10⟩ ⟨allR10,allMapR10⟩ ⟨allR11,allMapR11⟩

theorem changes : Changes := ⟨at_lower,at_upper⟩

theorem result (h : Boundaries) :
    densityE (100000/212943) = 0 ∧
      ∀ n, NegativeAt (12943/100000) n ∧ (D (12943/100000) n).det ≠ 0 :=
  changes.result Storage.tested h

theorem first_zero (h : Boundaries) {p : ℝ}
    (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p) :
    p ≤ 100000/212943 ∧ p < 0.46961 :=
  changes.first_zero Storage.tested h hp

end
end Theory.KitaevCut.Inset.Machine.Gain
