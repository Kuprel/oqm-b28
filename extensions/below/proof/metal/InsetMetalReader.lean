import Lean

/-!
# Reading packed rows for the kernel

The reader constructs an expression of type ℕ → ℕ from a rectangular
array of unsigned integers. All inequalities are propositions about the
resulting literals. They are verified independently by the kernel.
-/

open Lean Elab Term
namespace Theory.KitaevCut.Inset.Machine.Iron.Metal.Reader

private def readNat (data : ByteArray) (base : Nat) : Nat → Nat
  | 0 => 0
  | 1 =>
    let i := (base*8).toUSize
    if h : i.toNat + 8 ≤ data.size then (data.ugetUInt64LE i h).toNat else 0
  | n+2 =>
    let a := (n+2)/2
    readNat data base a + (readNat data (base+a) (n+2-a) <<< (64*a))
termination_by k => k

def sample (p : Nat) (f g : Nat → Nat) (i : Nat) : Nat :=
  cond (Nat.ble i p) (f i) (g i)

private def readRows (data : ByteArray) (bytes count : Nat) : Expr := Id.run do
  let ty := Lean.mkConst ``Nat
  let rec branch (start : Nat) : Nat → Expr
    | 0 => mkRawNatLit (if start < count then readNat data (start*(bytes/8)) (bytes/8) else 0)
    | h+1 =>
      let mid := start + 2^h
      if start ≥ count then mkRawNatLit 0 else
      let test := mkApp2 (Lean.mkConst ``Nat.ble) (mkBVar 0) (mkRawNatLit (mid-1))
      mkApp4 (Lean.mkConst ``_root_.cond [.succ .zero]) ty test (branch start h) (branch mid h)
  let rec tree (start : Nat) : Nat → Expr
    | 0 => mkLambda `i .default ty (branch start 5)
    | h+1 =>
      let mid := start + 2^(5+h)
      if start ≥ count then mkLambda `i .default ty (mkRawNatLit 0) else
      mkApp3 (Lean.mkConst ``sample) (mkRawNatLit (mid-1)) (tree start h) (tree mid h)
  return tree 0 ((count.log2+1)-5)

elab "metalRows% " path:str " size " bytes:num " count " count:num : term => do
  let b := bytes.getNat
  let n := count.getNat
  let data ← IO.FS.readBinFile path.getString
  if b % 8 != 0 || b == 0 || n == 0 || data.size != b*n then
    throwError "Unexpected size for packed rows"
  return readRows data b n

end Theory.KitaevCut.Inset.Machine.Iron.Metal.Reader
