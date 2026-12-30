import InsetWindow
import InsetJointProducts

/-!
# Constants at 50000/106383
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Inset.StrictPoint
open KitaevLimit Galerkin Set
noncomputable section

def low : Row :=
  ⟨0.428,1.532,0,0.00068,0.009*0.428,0.000205+0.000205⟩

def high : Row :=
  ⟨0.439375,1.494,0,0.00068,0.009*0.439375,0.000205+0.000205⟩

theorem budget :
    Window.Budget (12766/100000) 0.00000000594 low high 880 660 2.415 := by
  constructor
  all_goals try norm_num
  all_goals constructor <;> norm_num [low, high, Row.cost, Row.mu]

theorem splits : Newton.SplitBounds (12766/100000) 2.415 :=
  Joint.split_bounds (by norm_num)

end
end Theory.KitaevCut.Inset.StrictPoint
