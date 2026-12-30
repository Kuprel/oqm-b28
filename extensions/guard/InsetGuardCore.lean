import InsetSeedRows
import Kitaev.Check

/-!
# Exact verification of a weighted transition matrix

Use one signed, 280-bit digit per column. The same integer product
checks each of the two weighted Gram matrices.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Inset.Machine.Guard
open KitaevCheck

abbrev Rows := ℕ → ℕ
def bias : ℕ := 2^132
def radix : ℕ := 2^280
def digit (x k : ℕ) : ℕ := (x >>> (280*k)) % radix
def elem (x k : ℕ) : ℤ := (digit x k : ℤ) - bias
def sumDigits (n x : ℕ) : ℕ := x % (radix^n) % (radix-1)
def dot (n x y : ℕ) : ℤ :=
  (digit (x*y) (n-1) : ℤ) - (bias : ℤ) * (sumDigits n x + (sumDigits n y : ℤ)) +
    (n : ℤ) * (bias : ℤ) * (bias : ℤ)
def center (n : ℕ) : ℤ := (bias : ℤ) * (((radix^n-1)/(radix-1) : ℕ) : ℤ)
def total (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k+1 => total f k + f k

def baseTest (s : Dyadic.Data) (n : ℕ) (L T : Rows) (i : ℕ) : Bool :=
  decide (L i < radix^n) && decide (T i < radix^n) &&
  every (fun j =>
    let x := elem (L i) j
    decide (x.natAbs ≤ 2^25) && (decide (digit (L i) j = digit (T i) (n-1-j))) &&
    ((s.odd i == s.odd j) || (x == 0))) n

def productTest (s : Dyadic.Data) (n : ℕ) (L D : Rows) (i : ℕ) : Bool :=
  decide ((D i : ℤ) - center n =
    total (fun j => Dyadic.digit (s.rows i) j * ((L j : ℤ) - center n)) n)

def target (n x y u v i j : ℕ) : ℤ :=
  (80^2 * 2^168 : ℤ) * (dot n x y - if i = j then 2^40 else 0) -
    81^2 * dot n u v

def gramTest (s : Dyadic.Data) (n : ℕ) (L T D U : Rows) (i : ℕ) : Bool :=
  every (fun j => if s.odd i == s.odd j then
      decide ((target n (L i) (T j) (D i) (U j) i j).natAbs * (2*n) ≤ 80^2 * 2^208)
    else true) (i+1)

structure Proposal where
  fwd : Rows
  rev : Rows
  out : Rows
  back : Rows

def rowTest (s : Dyadic.Data) (n : ℕ) (V : Proposal) (i : ℕ) : Bool :=
  baseTest s n V.fwd V.rev i && productTest s n V.fwd V.out i &&
    productTest s n V.rev V.back i && gramTest s n V.fwd V.rev V.out V.back i

end Theory.KitaevCut.Inset.Machine.Guard
