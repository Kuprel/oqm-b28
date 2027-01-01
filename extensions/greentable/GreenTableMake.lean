import GreenTableBundle

/-!
# Preparing natural number literals from the number of sites
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevPauli.Ring.GreenTable
open Survival UnsolvedTargets GreenRows
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology
noncomputable section

variable {m n i j k N r s : ℕ} {a b t c p q K h z x y w d M θ α β δ η ε L : ℝ} {l : ℕ}

open Lean

def pack16 (x : Array Nat) : Nat := Id.run do
  let mut p := 0
  for y in x.reverse do p := (p <<< 16) + y
  return p

def litTree (x : Array Nat) : Expr := Id.run do
  let mut y := x.map (fun u => mkApp (mkConst ``GreenTable.leaf) (mkRawNatLit u))
  let d := (x.size-1).log2+1
  y := y ++ Array.replicate (2^d-y.size) y[0]!
  for _ in [:d] do
    let h := y.size/2
    let mut z := Array.emptyWithCapacity h
    for i in [:h] do
      let r := y[i+h]!
      z := z.push (mkApp2 (mkConst ``GreenTable.node) y[i]! r)
    y := z
  return y[0]!

def necklaces (N : Nat) : Array Nat × Array Nat := Id.run do
  let mut cls := Array.replicate (2^N) 0
  let mut rs := #[]
  for x in [:2^N] do
    let mut y := x
    let mut j := 0
    let mut z := x
    for _ in [:N] do
      j := j + y%2
      y := (y >>> 1) + ((y%2) <<< (N-1))
      z := min z y
    if j%2 == 1 then
      if z == x then
        cls := cls.set! x rs.size
        rs := rs.push x
      else cls := cls.set! x cls[z]!
  return (cls,rs)

def build (N s : Nat) (name : Name) : CoreM Unit := do
  let (cls,rs) := necklaces N
  let k := rs.size
  let mut z : Array Int := Array.replicate (k*k) 0
  let mut v : Array Int := z
  for i in [:k] do
    let x := rs[i]!
    for j in [:N] do
      let y := x ^^^ (1 <<< ((j+1)%N)) ^^^ (1 <<< ((j+2)%N))
      let t := i*k+cls[y]!
      let a := i*k+i
      v := v.set! t (v[t]!-1)
      if x.testBit j then
        v := v.set! a (v[a]!+2)
        z := z.set! t (z[t]!-(N:Int))
        z := z.set! a (z[a]!+(N:Int))
  let mut edges : Array (Nat × Nat × Int × Int) := #[]
  for i in [:k] do
    for j in [:k] do
      let a := i*k+j
      if v[a]! != 0 || z[a]! != 0 then
        edges := edges.push (i*k,j*k,v[a]!,z[a]!)
  let mut p : Nat := 0
  let mut poly := Array.replicate (k*k) 0
  let mut a : Array Int := Array.replicate (k*k) 0
  let mut b := a
  for h in [:2*k+1] do
    let mut curr : Array Int := Array.replicate (k*k) 0
    let mut tr : Int := 0
    for (ik,jk,vx,zx) in edges do
      tr := tr + vx*a[jk+ik/k]! + 2*zx*b[jk+ik/k]!
      for l in [:k] do
        curr := curr.set! (ik+l) (curr[ik+l]! - vx*a[jk+l]! - zx*b[jk+l]!)
    let d := if h == 0 then 1 else tr/(h:Int)
    p := (p <<< s) + d.toNat
    for i in [:k] do
      curr := curr.set! (i*k+i) (curr[i*k+i]!+d)
    if h+2 ≤ 2*k then
      for i in [:k*k] do
        poly := poly.set! i ((poly[i]! <<< s) + curr[i]!.toNat)
    b := a
    a := curr
  let enc (u : Array Int) := mkRawNatLit (pack16 (u.map (fun x => (x+32768).toNat)))
  let val := mkApp6 (mkConst ``Bundle.mk) (mkRawNatLit (pack16 cls))
    (mkRawNatLit (pack16 rs)) (enc z) (enc v) (mkRawNatLit p) (litTree poly)
  addDecl (.defnDecl {
    name := name
    levelParams := []
    type := mkConst ``Bundle
    value := val
    hints := .regular 1
    safety := .safe })

end
end Theory.KitaevPauli.Ring.GreenTable
