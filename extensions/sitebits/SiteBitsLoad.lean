import SiteBitsResult

/-!
# Reading untrusted site vectors as natural number literals
-/

set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Theory.KitaevCut.SiteBits
open Matrix Filter Set Join KitaevLimit Split TiltField Theory.KitaevCut.Localization
open SiteProof CutBits PackedCut Barrier
open scoped Topology
noncomputable section

variable {n i m : ℕ} {t a r s p : ℝ}
set_option exponentiation.threshold 512
variable {X Y Z J F : ℕ} {P H M e : ℤ} {w z f : Cube n → ℤ}

open Lean

def loadSites (path : System.FilePath) (n : ℕ) (stem : Name) : CoreM Unit := do
  let buf ← IO.FS.readBinFile path
  let d := 2^n
  unless buf.size == 16*(n-1)*d do throwError "unexpected site vector length"
  for i in [1:n] do
    let val := gather buf n ((i-1)*d) (2^127)
    addDecl (.defnDecl {
      name := stem.str ("v" ++ toString i)
      levelParams := []
      type := mkConst ``Nat
      value := mkRawNatLit val
      hints := .regular 1
      safety := .safe })

end
end Theory.KitaevCut.SiteBits
