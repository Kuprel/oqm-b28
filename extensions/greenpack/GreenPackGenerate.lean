import GreenPackBatch

/-!
# Preparing compact rows for each degree
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevPauli.Ring.GreenPack
open Survival UnsolvedTargets GreenRows GreenTable Theory.KitaevCut.PackedCut
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology
noncomputable section

variable {m n i j k N r s : ℕ} {a b t c p q K h z x y w d M θ α β δ η ε L : ℝ} {l : ℕ}

open Lean

def propose (N s : Nat) (name : Name) : CoreM Unit := do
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
  let mut p := 0
  let mask := 2^s-1
  let mut poly := Array.replicate ((2*k+1)*k) 0
  let mut a : Array Nat := Array.replicate k 0
  let mut b := a
  for h in [:2*k+1] do
    let mut curr : Array Int := Array.replicate k 0
    let mut tr : Int := 0
    for (ik,jk,vx,zx) in edges do
      let i := ik/k
      let j := jk/k
      let c : Int := ((((a[j]! >>> (s*i)) &&& mask):Nat):Int)
      let d : Int := ((((b[j]! >>> (s*i)) &&& mask):Nat):Int)
      tr := tr + vx*c + 2*zx*d
      curr := curr.set! i (curr[i]! - vx*(a[j]!:Int) - zx*(b[j]!:Int))
    let d := if h == 0 then 1 else tr/(h:Int)
    p := (p <<< s) + d.toNat
    b := a
    a := Array.replicate k 0
    for i in [:k] do
      let y := (curr[i]! + ((d.toNat <<< (s*i)):Nat)).toNat
      a := a.set! i y
      if h+2 ≤ 2*k then
        poly := poly.set! ((2*k-h-2)*k+i) y
  let raw := mkApp4 (mkConst ``Block.mk) (mkRawNatLit (pack16 cls))
    (mkRawNatLit (pack16 rs)) (mkRawNatLit p) (litTree poly)
  addDecl (.defnDecl {
    name := name
    levelParams := []
    type := mkConst ``Block
    value := raw
    hints := .regular 1
    safety := .safe })

end
end Theory.KitaevPauli.Ring.GreenPack
