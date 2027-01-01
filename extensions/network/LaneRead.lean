import LaneNetwork

/-!
# Reading a candidate as a tree of literal natural numbers
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Lane
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Splice ConeTest
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open Lean

/-- Make a candidate definition. The only data used in its body are literal natural
numbers. Each stored entry is a little-endian triple, rescaled by 512. -/
def readRows (path : System.FilePath) (n : ℕ) (name : Name) : CoreM Unit := do
  let data ← IO.FS.readBinFile path
  let d := 2^n
  unless data.size = d*d*3 do throwError "unexpected witness size"
  let mut rows : Array Expr := Array.emptyWithCapacity d
  for i in [:d] do
    let mut row : Nat := 0
    for j in [:d] do
      let off := (i*d+(d-1-j))*3
      let x := data[off]!.toNat + (data[off+1]!.toNat <<< 8) + (data[off+2]!.toNat <<< 16)
      row := (row <<< 64) + (x <<< 9)
    rows := rows.push (mkApp (mkConst ``leaf) (mkRawNatLit row))
  for k in [:n] do
    let mut next : Array Expr := Array.emptyWithCapacity (rows.size/2)
    for i in [:rows.size/2] do
      next := next.push (mkApp3 (mkConst ``ConeTest.split) (mkRawNatLit k) rows[2*i]! rows[2*i+1]!)
    rows := next
  let type ← mkArrow (mkApp (mkConst ``Cube) (mkRawNatLit n)) (mkConst ``Nat)
  addDecl (.defnDecl {
    name := name
    levelParams := []
    type := type
    value := rows[0]!
    hints := .regular 1
    safety := .safe })

end
end Theory.KitaevCut.Lane
