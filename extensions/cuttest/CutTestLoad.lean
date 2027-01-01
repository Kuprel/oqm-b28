import CutTestGap

/-!
# Untrusted data import for the packed check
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

def chunk (buf : ByteArray) (offset : ℕ) : ℕ :=
  let j := offset.toUSize
  if h : j.toNat + 8 ≤ buf.size then (buf.ugetUInt64LE j h).toNat else 0

def word (buf : ByteArray) (i : ℕ) : ℕ :=
  chunk buf (16*i) + (chunk buf (16*i+8) <<< 64)

/-- The correction vector is signed. Flipping its high bit adds the bias. -/
def gather (buf : ByteArray) (n start offset : ℕ) : ℕ := Id.run do
  let mut slots := Array.emptyWithCapacity (α := Nat) (2^n)
  for j in [:2^n] do
    slots := slots.push (word buf (start+j) ^^^ offset)
  let mut step := width
  for _ in [:n] do
    let d := slots.size / 2
    let mut out := Array.emptyWithCapacity d
    for j in [:d] do
      out := out.push (slots[2*j]! + (slots[2*j+1]! <<< step))
    step := step * 2
    slots := out
  return slots[0]!

/-- Guess the biased intermediate charge. The proof checks this literal independently. -/
def candidate (n p X : ℕ) : ℕ := Id.run do
  let slots := 2^n
  let bound := ((1:ℕ) <<< (width*slots)) - 1
  let mut parity := 0
  let mut value : ℤ := 0
  for j in [:n] do
    let stride := width*2^j
    let high := (bound / (((1:ℕ) <<< stride)+1)) <<< stride
    let Y := ((X >>> stride) &&& (bound ^^^ high)) ||| ((X <<< stride) &&& high)
    let R := (Y:ℤ) - 2 * ↑(Y &&& parity)
    value := value + p * R
    if j > 0 then
      let prev := (bound / (((1:ℕ) <<< (stride/2))+1)) <<< (stride/2)
      value := value + den * (R - ((Y:ℤ) - 2 * ↑(Y &&& (parity ^^^ prev))))
    parity := parity ^^^ high
  let T := (X:ℤ) - 2 * ↑(X &&& parity)
  let prev := (bound / (((1:ℕ) <<< (width*slots/2))+1)) <<< (width*slots/2)
  let last := (X:ℤ) - 2 * ↑(X &&& (parity ^^^ prev))
  return (value + p*T - den*last + ↑(broadcast width slots (2^236))).toNat

def proposeFile (path : System.FilePath) (n p h a : ℕ) (stem : Name) : CoreM Unit := do
  let buf ← IO.FS.readBinFile path
  let d := 2^n
  unless buf.size == 64+48*d && word buf 0 == n && word buf 1 == p &&
      word buf 2 == h && word buf 3 == a do throwError "invalid header or length"
  let X := gather buf n 4 0
  let Y := gather buf n (4+d) (2^127)
  let Z := gather buf n (4+2*d) 0
  let J := candidate n p Z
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
