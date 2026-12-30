import InsetWaveShow
import InsetExactResult

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6200
set_option exponentiation.threshold 1024
namespace Theory.KitaevCut.Inset.Machine.Iron.Rotor
open Matrix Guard StrictRun Coef Ends
noncomputable section


open Galerkin Transfer Fields

theorem eta_val : fee.val = (68/100000:ℝ) := by norm_num [fee,val]

theorem endpoint0 : cfg0.Display 1.01175 StrictPoint.low StrictGain.V0 := by
  refine matched basic0
    ⟨⟨_,StrictGain.sound0⟩,StrictGain.checked0,soundL0.equation⟩
    ⟨⟨_,StrictGain.sound0⟩,StrictGain.checked0,soundR0.equation⟩
    ⟨rfl,by decide,basic0.low.valid,soundL0.signs⟩
    ⟨rfl,by decide,basic0.upper.valid,soundR0.signs⟩ ?_ ?_ ?_ rfl rfl
  · rw [eta_val];change (68/100000:ℝ) = 0.00068;norm_num
  · change (4047/4000:ℝ) = 1.01175;norm_num
  · change (4047/4000:ℝ) = 1.01175;norm_num

theorem endpoint1 : cfg1.Display 1.0125 StrictPoint.high StrictGain.V1 := by
  refine matched basic1
    ⟨⟨_,StrictGain.sound1⟩,StrictGain.checked1,soundL1.equation⟩
    ⟨⟨_,StrictGain.sound1⟩,StrictGain.checked1,soundR1.equation⟩
    ⟨rfl,by decide,basic1.low.valid,soundL1.signs⟩
    ⟨rfl,by decide,basic1.upper.valid,soundR1.signs⟩ ?_ ?_ ?_ rfl rfl
  · rw [eta_val];change (68/100000:ℝ) = 0.00068;norm_num
  · change (81/80:ℝ) = 1.0125;norm_num
  · change (81/80:ℝ) = 1.0125;norm_num

theorem realization : StrictPoint.Displays := ⟨endpoint0,endpoint1⟩

end
end Theory.KitaevCut.Inset.Machine.Iron.Rotor
