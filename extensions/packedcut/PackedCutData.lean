import PackedCutTest

/-!
# Generating a proposed column from its scalar polynomial
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevCut.PackedCut
open Finset Matrix KitaevLimit Set SourcePoly Theory.KitaevCut.Localization
noncomputable section

variable {m n i j k N r s : ℕ} {a b t c p q K h z x y w d M θ : ℝ} {l : ℕ}

def leaf (a : ℕ) : Cube 0 → ℕ := fun _ => a
def split (f g : Cube n → ℕ) : Cube (n+1) → ℕ := Sum.elim f g

/- Only the resulting natural number literals occur in a candidate.
The proof checks their bounds, recurrence, sum and adjacent signs. -/
def mergeAction (slope : Bool) (next : Array Int → Array Int) (v : Array Int) :
    Array Int := Id.run do
    let d := v.size / 2
    let mut a := Array.emptyWithCapacity d
    let mut b := Array.emptyWithCapacity d
    for i in [:d] do
      a := a.push v[2*i]!
      b := b.push v[2*i+1]!
    let l := next a
    let r := next b
    let mut y := Array.emptyWithCapacity v.size
    for i in [:d] do
      if slope then
        y := (y.push (l[i]!+b[i]!)).push (a[i]!-r[i]!)
      else
        y := (y.push l[i]!).push (-r[i]!-2*b[i ^^^ (if d > 1 then 1 else 0)]!)
    return y
def candidateAction (slope : Bool) (n : ℕ) : Array Int → Array Int :=
  (List.range n).foldl (fun next _ => mergeAction slope next)
    (fun v => if slope then v else #[-v[0]!])

open Lean

def propose (path : System.FilePath) (n s r : ℕ) (stem : Name) : CoreM Unit := do
  let d := 2^n
  let mut a : Array Int := #[]
  for line in ← IO.FS.lines path do
    let some k := line.trimAscii.toString.toInt? | throwError "invalid coefficient"
    a := a.push k
  unless a.size = d+1 do throwError "unexpected polynomial length"
  let u : Int := 2^r
  let mut p := 0
  let mut q := u.toNat
  let mut slots : Array Nat := Array.replicate d 0
  let mut v : Array Int := Array.replicate d 0
  for i in [:d] do
    let j := d-i
    p := (p <<< s) + (a[j]!+u).toNat
    let mut w := (candidateAction false n v).map (fun x => -x)
    w := w.set! 0 (a[j]! + w[0]!)
    v := (candidateAction true n w).map (fun x => x / ((n:Int)+1))
    let mut mass : Int := 0
    for k in [:d] do
      mass := mass + v[k]!
      slots := slots.set! k ((slots[k]! <<< s) + (v[k]!+u).toNat)
    q := (q <<< s) + (mass+u).toNat
  p := (p <<< s) + (a[0]!+u).toNat
  let mut tree := slots.map (fun x => mkApp (mkConst ``leaf) (mkRawNatLit x))
  for k in [:n] do
    let h := tree.size / 2
    let mut next : Array Expr := Array.emptyWithCapacity h
    for i in [:h] do
      next := next.push (mkApp3 (mkConst ``PackedCut.split) (mkRawNatLit k) tree[i]! tree[i+h]!)
    tree := next
  let type ← mkArrow (mkApp (mkConst ``Cube) (mkRawNatLit n)) (mkConst ``Nat)
  for (tag,ty,val) in [("p", mkConst ``Nat, mkRawNatLit p), ("q", mkConst ``Nat, mkRawNatLit q),
                       ("w", type, tree[0]!)] do
    addDecl (.defnDecl {
      name := stem.str tag
      levelParams := []
      type := ty
      value := val
      hints := .regular 1
      safety := .safe })

end
end Theory.KitaevCut.PackedCut
