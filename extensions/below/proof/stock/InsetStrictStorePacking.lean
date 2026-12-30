import InsetStrictStoreCoeffs

/-!
# Packed columns and disjoint masks for the two parities

Each digit has 544 bits. The digits of a column are biased by 2^167.
The row used for the output functional has the same bias.
-/

set_option autoImplicit false
set_option exponentiation.threshold 1024
namespace Theory.KitaevCut.Inset.Machine.StrictStorage
open KitaevCheck Guard

def base : ℕ := 2^544
def place (n : ℕ) : ℕ := 1 <<< (544*n)
def ones (n : ℕ) : ℕ := (place n - 1) / (base - 1)
def lane (x i : ℕ) : ℕ := (x >>> (544*i)) % base
def lift (n bias x : ℕ) : ℤ := (x : ℤ) - (bias * ones n : ℕ)
def small (x : ℤ) : Bool := decide (x.natAbs ≤ 2^167)

structure Table where
  L : Rows
  K : Rows
  R : Rows
  H : Rows
  y : ℕ
  x : ℕ
  endVec : ℕ
  evenMask : ℕ
  oddMask : ℕ

def short (n x : ℕ) : ℤ := lift n (2^167) x
def select (c : Table) (t : Bool) := if t then c.oddMask else c.evenMask

def matchesAt (v i : ℕ) (x : ℤ) : Bool :=
  decide ((lane v i : ℤ) - 2^167 = x) && small x

def colTest (d : Source) (n : ℕ) (c : Table) (j : ℕ) : Bool :=
  decide (c.L j < place n) && decide (c.K j < place n) &&
  decide (c.R j < place n) && decide (c.H j < place n) &&
  small (delay d j) && every (fun i =>
    matchesAt (c.L j) i (L d i j) && matchesAt (c.K j) i (K d i j) &&
    matchesAt (c.R j) i (R d i j) && matchesAt (c.H j) i (H d i j)) n

def vectors (d : Source) (n : ℕ) (c : Table) : Bool :=
  decide (c.y < place n) && decide (c.x < place n) &&
  decide (c.endVec < place (4*n+2)) &&
  decide (c.evenMask < place (4*n+2)) && decide (c.oddMask < place (4*n+2)) &&
  every (fun i => matchesAt c.y i (cy d i) && matchesAt c.x i (cx d i)) n &&
  every (fun i =>
    let l := addr n i
    let t := odd d.s l
    matchesAt c.endVec i (last d l) && small (front d l) &&
    (t || decide (last d l = 0)) &&
    decide (lane c.evenMask i = if t then 0 else 1) &&
    decide (lane c.oddMask i = if t then 1 else 0)) (4*n+2)

end Theory.KitaevCut.Inset.Machine.StrictStorage
