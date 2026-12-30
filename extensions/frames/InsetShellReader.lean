import InsetShellCore
import InsetGuardReader

/-!
# Reading lists of signed integers and pairs of indices

This elaborator supplies terms. No correctness judgment is made by
the elaborator. All identities are ordinary kernel propositions.
-/

open Lean Elab Term
namespace Theory.KitaevCut.Inset.Machine.Shell.Reader

private def readNat (data : ByteArray) (base : Nat) : Nat → Nat
  | 0 => 0
  | 1 => data[base]!.toNat
  | n+2 =>
    let a := (n+2)/2
    readNat data base a + (readNat data (base+a) (n+2-a) <<< (8*a))
termination_by k => k

private def items (data : ByteArray) (width : Nat) : Array Expr × Nat := Id.run do
  let tp := Lean.mkConst ``Entry
  let mut out := #[]
  let mut p := 0
  for _ in [:988] do
    let mut xs := mkApp (Lean.mkConst ``List.nil [.zero]) tp
    let n := data[p]!.toNat
    p := p+1
    for _ in [:n] do
      let i := mkRawNatLit data[p]!.toNat
      let j := mkRawNatLit data[p+1]!.toNat
      let val := mkRawNatLit (readNat data (p+3) width)
      let z := if data[p+2]! == 0 then Lean.mkConst ``Int.ofNat else Lean.mkConst ``Int.negSucc
      let t := mkApp3 (Lean.mkConst ``Entry.mk) i j (mkApp z val)
      xs := mkApp3 (Lean.mkConst ``List.cons [.zero]) tp t xs
      p := p+width+3
    out := out.push xs
  return (out,p)

private def table (a : Array Expr) : Expr := Id.run do
  let ty := mkApp (Lean.mkConst ``List [.zero]) (Lean.mkConst ``Entry)
  let nil := mkApp (Lean.mkConst ``List.nil [.zero]) (Lean.mkConst ``Entry)
  let rec branch (start : Nat) : Nat → Expr
    | 0 => if h : start < a.size then a[start] else nil
    | h+1 =>
      let mid := start + 2^h
      if start ≥ a.size then nil else
      let test := mkApp2 (Lean.mkConst ``Nat.ble) (mkBVar 0) (mkRawNatLit (mid-1))
      mkApp4 (Lean.mkConst ``_root_.cond [.succ .zero]) ty test (branch start h) (branch mid h)
  return mkLambda `i .default (Lean.mkConst ``Nat) (branch 0 10)

elab "shellGrid% " path:str " size " width:num : term => do
  let d ← IO.FS.readBinFile path.getString
  let (values,idx) := items d width.getNat
  if d.size != idx then throwError "Unexpected length for sparse coefficients"
  return table values

end Theory.KitaevCut.Inset.Machine.Shell.Reader
