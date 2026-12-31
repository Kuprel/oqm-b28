import InsetWindow
import InsetJointProducts

/-!
# The two revised rows at 100000/212943

The derivative tests have zero overlap term. The residual is bounded
using the original 1,115-state certificate.
-/
set_option autoImplicit false
namespace Theory.KitaevCut.Inset.WindowCertified
open KitaevLimit Galerkin Set
noncomputable section

def low : Row :=
  ⟨0.428,1.532,0,0.000302,0.00432*0.428,0.000110+0.000116⟩

def high : Row :=
  ⟨0.439375,1.494,0,0.000425,0.00565*0.439375,0.000164+0.000170⟩

theorem budget :
    Window.Budget (12943/100000) 4.562e-9 low high 1020 744 2.415 := by
  constructor
  all_goals try norm_num
  all_goals constructor <;> norm_num [low, high, Row.cost, Row.mu]

theorem splits : Newton.SplitBounds (12943/100000) 2.415 :=
  Joint.split_bounds (by norm_num)

end
end Theory.KitaevCut.Inset.WindowCertified

