import InsetJointStorage
import InsetJointVerified

/-!
# A uniform split bound on the smaller annulus

No assumption about a series representation, a numerical solver
or an external certificate is needed for this estimate.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Inset.Joint
open Finset Separator Lengths
noncomputable section

theorem split_bounds {e : ℝ} (he : e ∈ Set.Icc (0.08:ℝ) 0.13) :
    Newton.SplitBounds e 2.415 :=
  (Grid.storage Data.checked he).products cost_ok.1 cost_ok.2

theorem interval {e : ℝ} (he : e ∈ Set.Icc (647/5000:ℝ) (12943/100000)) :
    Newton.SplitBounds e 2.415 := split_bounds ⟨by linarith [he.1],by linarith [he.2]⟩

theorem earlier_point : Newton.SplitBounds (647/5000) 2.415 := split_bounds (by norm_num)

theorem window : Newton.SplitBounds (12943/100000) 2.415 := split_bounds (by norm_num)

end
end Theory.KitaevCut.Inset.Joint
