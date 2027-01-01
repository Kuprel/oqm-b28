import CutSeqResult

/-!
# Constructing the intermediate candidate by repeated shifts
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Theory.KitaevCut.CutBits
open Matrix Finset Set KitaevLimit Theory.KitaevCut.Localization PackedCut Barrier
noncomputable section
variable {n j k i s r m l : ℕ} {a b p h L M e t d : ℤ} {X Y Z : ℕ}

set_option exponentiation.threshold 512

variable {v w y z : Cube n → ℤ}

open Lean

/-- Guess the biased intermediate charge. The proof checks this literal independently. -/
def accelerated (n p X : ℕ) : ℕ := Id.run do
  let slots := 2^n
  let bound := ((1:ℕ) <<< (width*slots)) - 1
  let mut parity := 0
  let mut prev := 0
  let mut value : ℤ := 0
  for j in [:n] do
    let stride := width*2^j
    let mut high := (((1:ℕ) <<< stride)-1) <<< stride
    let mut size := stride*2
    for _ in [:n-j-1] do
      high := high ||| (high <<< size)
      size := size*2
    let Y := ((X >>> stride) &&& (bound ^^^ high)) ||| ((X <<< stride) &&& high)
    let R := (Y:ℤ) - 2 * ↑(Y &&& parity)
    value := value + p * R
    if j > 0 then
      value := value + den * (R - ((Y:ℤ) - 2 * ↑(Y &&& (parity ^^^ prev))))
    parity := parity ^^^ high
    prev := high
  let T := (X:ℤ) - 2 * ↑(X &&& parity)
  let last := (X:ℤ) - 2 * ↑(X &&& (parity ^^^ prev))
  return (value + p*T - den*last + ↑(broadcast width slots (2^236))).toNat

def quickFile (path : System.FilePath) (n p h a : ℕ) (stem : Name) : CoreM Unit := do
  let buf ← IO.FS.readBinFile path
  let d := 2^n
  unless buf.size == 64+48*d && word buf 0 == n && word buf 1 == p &&
      word buf 2 == h && word buf 3 == a do throwError "invalid header or length"
  let X := gather buf n 4 0
  let Y := gather buf n (4+d) (2^127)
  let Z := gather buf n (4+2*d) 0
  let J := accelerated n p Z
  for (tag, val) in [("X", X), ("Y", Y), ("Z", Z), ("J", J)] do
    addDecl (.defnDecl {
      name := stem.str tag
      levelParams := []
      type := mkConst ``Nat
      value := mkRawNatLit val
      hints := .regular 1
      safety := .safe })


end
end Theory.KitaevCut.CutBits
