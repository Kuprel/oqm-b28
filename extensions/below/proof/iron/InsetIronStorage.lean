import InsetIronProduct
import InsetGuardReader

/-!
# Integer inputs to a storage inequality

The root has one scalar and two groups of n inputs. An intermediate
image keeps all products within two fixed-point scales. The storage
and the final inequality each have their own square factor.
-/
set_option autoImplicit false
set_option exponentiation.threshold 2048
namespace Theory.KitaevCut.Inset.Machine.Iron
open Board KitaevCheck
open Guard (Rows)

def scale : ℕ := 2^224
def radius : ℕ := 2^248
def wiggle : ℕ := 2^254
def gap : ℕ := 2^176
def width (n : ℕ) := 1+2*n

def slab (n : ℕ) (X : Rows) : Board := raw n radius X

def diag (c : ℤ) : Board where
  cell i j := if i = j then c else 0
  row i := c * (radix:ℤ)^i
  cap := c.natAbs

def block (k n : ℕ) (D : Board) : Board where
  cell i j := if k ≤ i ∧ i < k+n ∧ k ≤ j ∧ j < k+n then D.cell (i-k) (j-k) else 0
  row i := if k ≤ i ∧ i < k+n then D.row (i-k) * (radix:ℤ)^k else 0
  cap := D.cap

def twice (n : ℕ) (D : Board) := (block 1 n D).add (block (1+n) n D)

def rowSmall (n : ℕ) (A : Board) (i : ℕ) : Bool := A.check n wiggle i

def agree (n : ℕ) (A B : Board) (i : ℕ) :=
  rowSmall n (A.sub (B.scale scale)) i

def squareRow (n : ℕ) (A C : Board) (i : ℕ) :=
  agree n (tProd n C C) (A.sub (diag gap)) i

def symmetricRow (_n : ℕ) (A : Board) (i : ℕ) :=
  every (fun j => decide (A.cell i j = A.cell j i)) (i+1)

structure Storage where
  P : Rows
  K : Rows
  D : Rows
  E : Rows
  Q : Rows
  C : Rows
  F : Rows

namespace Storage

variable (s : Storage) (n : ℕ)

def root := slab (width n) s.P
def cost := slab n s.K
def store := slab n s.D
def image := slab (width n) s.E
def result := slab (width n) s.Q
def high := slab (width n) s.C
def low := slab n s.F

def input (i : ℕ) :=
  checkRaw (width n) radius s.P i && checkRaw n radius s.K i && checkRaw n radius s.D i &&
    checkRaw (width n) radius s.E i && checkRaw n radius s.F i && symmetricRow n (s.store n) i

def output (i : ℕ) := checkRaw (width n) radius s.Q i && checkRaw (width n) radius s.C i

def advance := agree (width n) (prod n ((s.cost n).sub (s.store n)) (s.root n)) (s.image n)
def join := agree (width n) (tProd n (s.root n) (s.image n)) ((s.result n).sub (twice n (s.store n)))
def reserve := squareRow n (s.store n) (s.low n)
def guard := squareRow (width n) (s.result n) (s.high n)

structure Checked : Prop where
  input : ∀ i < n, s.input n i = true
  output : ∀ i < width n, s.output n i = true
  advance : ∀ i < n, s.advance n i = true
  join : ∀ i < width n, s.join n i = true
  reserve : ∀ i < n, s.reserve n i = true
  guard : ∀ i < width n, s.guard n i = true

end Storage
end Theory.KitaevCut.Inset.Machine.Iron
