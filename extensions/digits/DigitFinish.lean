import DigitPart000
import DigitPart100
import DigitPart200
import DigitPart300
import DigitPart400
import DigitPart500
import DigitPart600
import DigitPart700

/-!
# Every pair of products at six sites
-/

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
namespace Theory.KitaevCut.Products.Rays
open _root_.Theory.KitaevCut.Products Matrix
noncomputable section


theorem certificate5 : Certificate rays5 :=
  certify_cover first5 (Covers.join (Covers.join (Covers.join cover0 cover100) (Covers.join cover200 cover300)) (Covers.join (Covers.join cover400 cover500) (Covers.join cover600 cover700)))

theorem every_word5 : Words 5 := words_of_certificate certificate5

end
end Theory.KitaevCut.Products.Rays
