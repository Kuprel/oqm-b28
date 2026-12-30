import InsetGuardDot
import InsetGuardJoin

/-!
# Integer checks for the 496 by 492 overlap estimate

The forward coordinate of the source Gram and the column of the second
product are stored backwards to align the middle digit of a product.
-/

set_option autoImplicit false
set_option exponentiation.threshold 512
namespace Theory.KitaevCut.Inset.Machine.Minor
open Guard KitaevCheck

structure ListData where
  e : Rows
  f : Rows
  k : Rows
  t : Rows
  rt : Rows
  w : Rows
  c : Rows
  rc : Rows

def rev (d x j : ℕ) := elem x (d-1-j)
def safe (x j : ℕ) : Bool := decide (digit x j < 2*bias)

def rowsE (v : ListData) (i j : ℕ) : Bool :=
  safe (v.e i) j && decide ((rev 496 (v.e i) j).natAbs ≤ 2^128) &&
    decide (rev 496 (v.e i) j = rev 496 (v.e j) i) &&
    safe (v.c i) j && decide (elem (v.c i) j = rev 496 (v.rc i) j)

def rowsT (v : ListData) (i j : ℕ) : Bool :=
  safe (v.t i) j && decide ((elem (v.t i) j).natAbs ≤ 2^112) &&
    decide (elem (v.t i) j = rev 492 (v.rt i) j) &&
    safe (v.w i) j && decide ((rev 492 (v.w i) j).natAbs ≤ 2^120)

def rowsF (v : ListData) (i j : ℕ) : Bool :=
  safe (v.f i) j && decide ((elem (v.f i) j).natAbs ≤ 2^128) &&
    decide (elem (v.f i) j = elem (v.f j) i)

def timesE (v : ListData) (i j : ℕ) : ℤ :=
  dot 496 (v.k i) (v.e j) - elem (v.t j) i * 2^108

def timesF (v : ListData) (i j : ℕ) : ℤ :=
  dot 492 (v.f i) (v.rt j) - rev 492 (v.w j) i * 2^98

def timesC (v : ListData) (i j : ℕ) : ℤ :=
  rev 496 (v.e i) j * 2^122 - 400 *
    (dot 492 (v.t i) (v.w j) + dot 496 (v.c i) (v.rc j) + if i = j then 2^185 else 0)

def products (v : ListData) (i j : ℕ) : Bool :=
  safe (v.k i) j && decide ((timesE v i j).natAbs ≤ 2^107) &&
    decide ((timesF v i j).natAbs ≤ 2^97)

def packet (v : ListData) (i : ℕ) : Bool :=
  every (rowsE v i) 496 && every (rowsT v i) 492 &&
    every (fun j => decide ((timesC v i j).natAbs ≤ 400*2^170)) 496 &&
    (if i < 492 then every (rowsF v i) 492 && every (products v i) 496 else true)

def Accepted (v : ListData) := ∀ i < 496, packet v i = true

end Theory.KitaevCut.Inset.Machine.Minor
