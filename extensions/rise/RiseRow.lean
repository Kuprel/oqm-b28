import Cache

/-!
# Matrix test for the endpoint 0.460135

The main point is 0.46013. Multiply its integer rows by 3 and subtract
rows at 0.46012 with an auxiliary boundary chosen so that division by
2 gives the desired inequality. The test uses a new common witness
for this pair of endpoints.
-/

set_option autoImplicit false
namespace Theory.KitaevBatch.Advance

def stepScale : Int := 36028797018963968

def addBack : Int := 0
def kept : Int := 268435456

def wideResidual (m : Nat) (p : Layout) (w : Witness) (a b : Endpoint) (c : Cache) (i : Nat) : Int :=
  stepScale * (3 * terms m p w b 46013 i - terms m p w a 46012 i +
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

end Theory.KitaevBatch.Advance
