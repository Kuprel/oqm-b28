import Lean

/-!
# Reading packed rows for the kernel

The reader constructs an expression of type ℕ → ℕ from a rectangular
array of unsigned integers. All inequalities are propositions about the
resulting literals. They are verified independently by the kernel.
-/

open Lean Elab Term
namespace Theory.KitaevCut.Inset.Machine.Guard.Reader

private def readNat (data : ByteArray) (base : Nat) : Nat → Nat
  | 0 => 0
  | 1 => data[base]!.toNat
  | n+2 =>
    let a := (n+2)/2
    readNat data base a + (readNat data (base+a) (n+2-a) <<< (8*a))
termination_by k => k

private def readRows (data : ByteArray) (bytes count : Nat) : Expr := Id.run do
  let ty := Lean.mkConst ``Nat
  let rec branch (start : Nat) : Nat → Expr
    | 0 => mkRawNatLit (if start < count then readNat data (start*bytes) bytes else 0)
    | h+1 =>
      let mid := start + 2^h
      if start ≥ count then mkRawNatLit 0 else
      let test := mkApp2 (Lean.mkConst ``Nat.ble) (mkBVar 0) (mkRawNatLit (mid-1))
      mkApp4 (Lean.mkConst ``_root_.cond [.succ .zero]) ty test (branch start h) (branch mid h)
  return mkLambda `i .default ty (branch 0 (count.log2+1))

elab "guardRows% " path:str " size " bytes:num " count " count:num : term => do
  let b := bytes.getNat
  let n := count.getNat
  let data ← IO.FS.readBinFile path.getString
  if b == 0 || n == 0 || data.size != b*n then
    throwError "Unexpected size for packed rows"
  return readRows data b n

end Theory.KitaevCut.Inset.Machine.Guard.Reader
