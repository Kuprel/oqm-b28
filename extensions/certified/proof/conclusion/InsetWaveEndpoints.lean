import InsetWaveShow
import InsetExactResult

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6200
set_option exponentiation.threshold 1024
namespace Theory.KitaevCut.Inset.Machine.Iron.Rotor
open Matrix Guard ZeroRun Coef Ends
noncomputable section


open Galerkin Transfer Fields


theorem endpoint0 : cfg0.Display 1.01175 WindowCertified.low Gain.V0 := by
  refine matched basic0
    ⟨⟨_,Gain.sound0⟩,Gain.checked0,soundL0.equation⟩
    ⟨⟨_,Gain.sound0⟩,Gain.checked0,soundR0.equation⟩
    ⟨rfl,by decide,basic0.low.valid,soundL0.signs⟩
    ⟨rfl,by decide,basic0.upper.valid,soundR0.signs⟩ ?_ ?_ ?_ rfl rfl
  · change ((302:ℤ):ℝ)/(1000000:ℕ) = 0.000302; norm_num
  · change (4047/4000:ℝ) = 1.01175;norm_num
  · change (4047/4000:ℝ) = 1.01175;norm_num

theorem endpoint1 : cfg1.Display 1.0125 WindowCertified.high Gain.V1 := by
  refine matched basic1
    ⟨⟨_,Gain.sound1⟩,Gain.checked1,soundL1.equation⟩
    ⟨⟨_,Gain.sound1⟩,Gain.checked1,soundR1.equation⟩
    ⟨rfl,by decide,basic1.low.valid,soundL1.signs⟩
    ⟨rfl,by decide,basic1.upper.valid,soundR1.signs⟩ ?_ ?_ ?_ rfl rfl
  · change ((425:ℤ):ℝ)/(1000000:ℕ) = 0.000425; norm_num
  · change (81/80:ℝ) = 1.0125;norm_num
  · change (81/80:ℝ) = 1.0125;norm_num

theorem realization : WindowCertified.Displays := ⟨endpoint0,endpoint1⟩

end
end Theory.KitaevCut.Inset.Machine.Iron.Rotor
