import CutBlocksRoot
import CutFastLoad

/-!
# Proposing blocks from the three certificate vectors
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Theory.KitaevCut.CutBits
open Matrix Finset Set KitaevLimit Theory.KitaevCut.Localization PackedCut Barrier
noncomputable section
variable {n j k i s r m l : ℕ} {a b p h L M e t d : ℤ} {X Y Z : ℕ}

set_option exponentiation.threshold 512

variable {c : ℕ} {W V U R : Cube c → ℕ}

open Lean

def slab (buf : ByteArray) (k c start offset i : ℕ) : ℕ := Id.run do
  let mut slots := Array.emptyWithCapacity (α := Nat) (2^k)
  for j in [:2^k] do
    slots := slots.push (word buf (start + i + (j <<< c)) ^^^ offset)
  let mut step := width
  for _ in [:k] do
    let d := slots.size / 2
    let mut out := Array.emptyWithCapacity d
    for j in [:d] do
      out := out.push (slots[2*j]! + (slots[2*j+1]! <<< step))
    step := step * 2
    slots := out
  return slots[0]!

/-- This proposes the intermediate numbers only. The proof verifies them with midTest. -/
def middles (k c p : ℕ) (Z : Array Nat) : Array Nat := Id.run do
  let offset : ℤ := ↑(broadcast width (2^k) (2^236))
  let even := broadcast (2*width) (2^(k-1)) ((2:ℕ)^width-1)
  let mut values := Z.map fun x => (accelerated k p x:ℤ) - offset
  for j in [:c] do
    let b := c-1-j
    let bit := 2^b
    for i in [:2^c] do
      let near := Z[i ^^^ bit]!
      let value := values[i]!
      if i &&& bit == 0 then
        values := values.set! i (value + p * (near:ℤ))
      else
        let across := if j == 0 then
          ((Z[i]! &&& even) <<< width) ||| ((Z[i]! >>> width) &&& even)
          else Z[i ^^^ (bit*2)]!
        values := values.set! i (p * (near:ℤ) - value - 2*den*↑across)
  return values.map (fun x => (x + offset).toNat)

def atom (x : ℕ) : Cube 0 → ℕ := fun _ => x
def node (c : ℕ) (l r : Cube c → ℕ) : Cube (c+1) → ℕ := Sum.elim l r

def putTree (name : Name) (c : ℕ) (data : Array Nat) : CoreM Unit := do
  let mut tree := data.map (fun x => mkApp (mkConst ``atom) (mkRawNatLit x))
  for j in [:c] do
    let h := tree.size / 2
    let mut next : Array Expr := Array.emptyWithCapacity h
    for i in [:h] do
      next := next.push (mkApp3 (mkConst ``CutBits.node) (mkRawNatLit j) tree[i]! tree[i+h]!)
    tree := next
  let type ← mkArrow (mkApp (mkConst ``Cube) (mkRawNatLit c)) (mkConst ``Nat)
  addDecl (.defnDecl {
    name := name
    levelParams := []
    type := type
    value := tree[0]!
    hints := .regular 1
    safety := .safe })

/-- The three files concatenate to the original binary certificate. -/
def putInputs (dir : System.FilePath) (k c p h a : ℕ) (stem : Name) : CoreM Unit := do
  let n := k+c
  let d := 16*2^n
  let w ← IO.FS.readBinFile (dir / s!"cut{n}-w.bin")
  let y ← IO.FS.readBinFile (dir / s!"cut{n}-y.bin")
  let z ← IO.FS.readBinFile (dir / s!"cut{n}-z.bin")
  unless 0 < k && w.size == 64+d && y.size == d && z.size == d &&
      word w 0 == n && word w 1 == p && word w 2 == h && word w 3 == a do
    throwError "invalid shape or header"
  let ids := Array.range (2^c)
  let X := ids.map (slab w k c 4 0)
  let Y := ids.map (slab y k c 0 (2^127))
  let Z := ids.map (slab z k c 0 0)
  let J := middles k c p Z
  for (tag, val) in [("X", X), ("Y", Y), ("Z", Z), ("J", J)] do
    putTree (stem.str tag) c val


end
end Theory.KitaevCut.CutBits
