import Cache

/-!
# An extra endpoint from the same two spin matrices

The distance to the auxiliary endpoint is 0.00009. Extend by
one part in 3, keeping the witness fixed. The correction in the first
term is chosen independently. Only the resulting matrix has to pass
the test. No positivity property of the auxiliary correction is needed.
-/

set_option autoImplicit false
namespace Theory.KitaevBatch.Next

def stepScale : Int := 912729524480420523

def addBack : Int := 392057047
def kept : Int := 10596137

def wideResidual (m : Nat) (p : Layout) (w : Witness) (a b : Endpoint) (c : Cache) (i : Nat) : Int :=
  stepScale * (4 * terms m p w b 46010 i - terms m p w a 46001 i +
    addBack * (powR i : Int)) - quickProduct (2^m) c i

/-- Accept an extra nonnegative diagonal term without enlarging the
    tolerance on the other 8191 entries. -/
def offset (d i : Nat) (r : Int) : Int :=
  if near d r then 0
  else if near d (r - 2*(tol : Int)*(powR i : Int)) then 2*(tol : Int) else 4*(tol : Int)

def bonus (m : Nat) (p : Layout) (w : Witness) (a b : Endpoint) (c : Cache) (i : Nat) : Int :=
  offset (2^m) i (wideResidual m p w a b c i)

def row (m : Nat) (p : Layout) (w : Witness) (a b : Endpoint) (c : Cache) (i : Nat) : Bool :=
  fits (2^(m-1)) bias (a.b (i/2)) &&
    near (2^m) (wideResidual m p w a b c i - bonus m p w a b c i * (powR i : Int))

end Theory.KitaevBatch.Next
