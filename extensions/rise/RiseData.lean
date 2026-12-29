import RiseRow
import BatchLo460135
import Tails
import Pack

/-! Read one additional factor. The left certificate supplies the shared local witness. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false
set_option shiftLeft.threshold 1310720

namespace Theory.Batched460135
open KitaevBatch KitaevBatch.Pack

private def extraB : KitaevBatch.Code := by_elab Data.read "data/virtual.bin" 4096 false
noncomputable def virtualLo : Endpoint := ⟨extraB, lo.g⟩
private def pairNext : Sections × Cache := by_elab Tails.read "data/extrapolated.bin" 8192 5
noncomputable def factorNext : Columns := Tails.joined pairNext.1
def fastNext : Cache := pairNext.2
private def maskNext : Nat := by_elab return Lean.mkRawNatLit ((2*bias-1)*ones 8192)

theorem cacheNext : fastNext = factorNext.cache :=
  Tails.trim_ok (x := pairNext.1) (by decide +kernel) (by rfl)

theorem validNext : factorNext.valid 8192 = true :=
  valid_of_quick (mask := maskNext) (by rfl) (by decide +kernel)

end Theory.Batched460135
