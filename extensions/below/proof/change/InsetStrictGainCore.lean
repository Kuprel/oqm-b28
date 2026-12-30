import InsetStrictStoreLanes

/-!
# Integer checks for the change in the derivative

The scalar field of the storage forms is real. The displayed candidates
use integer coefficients in units 2^(-112). The two branch updates are
stored by output coordinate, so the same data suffice for both products.
-/

set_option autoImplicit false
set_option exponentiation.threshold 1024
namespace Theory.KitaevCut.Inset.Machine.StrictGain
open Guard (Rows total)
open Machine.StrictStorage

def size (n x : ℕ) : Bool :=
  decide (x < place n) && decide (x &&& ((StrictStorage.base-2^116)*ones n) = 0)
def cell (x j : ℕ) : ℤ := (lane x j : ℤ) - 2^115
def strip (n x : ℕ) := lift n (2^115) x

def near (n y : ℕ) (z : ℤ) :=
  decide (biased n (2^542+y) z &&& ((StrictStorage.base-2*y)*ones n) = 2^542 * ones n)

def combine (n m : ℕ) (g : ℕ → ℤ) (A : Rows) : ℤ :=
  total (fun k => if g k = 0 then 0 else g k * strip m (A k)) n

def gram (n : ℕ) (L : Rows) (i : ℕ) : ℤ := combine n n (fun k => cell (L k) i) L

def mid (n : ℕ) (A S : Rows) (i : ℕ) : ℕ :=
  biased n (2^256) (combine n n (fun k => cell (A k) i) S)

def midCell (x i : ℕ) : ℤ := (lane x i : ℤ) - 2^256

def quadratic (n : ℕ) (A S : Rows) (i : ℕ) : ℤ :=
  combine n (n+2) (midCell (mid n A S i)) A

structure Data where
  U : ℕ
  out : ℕ
  A : Rows
  B : Rows
  start : Rows
  stop : Rows
  current : Rows
  clear : Rows
  factor : Rows

def clearRow (d : ℕ) (S C : Rows) (i : ℕ) : ℤ :=
  strip d (S i % place d) * 2^112 - gram d C i - 2^184 * place i

def pad (n : ℕ) (S : Rows) (i : ℕ) : ℤ :=
  if i < n then strip n (S i) else 0

def delta (n : ℕ) (D : Data) (i : ℕ) : ℤ :=
  let t := cell D.U i * strip (n+2) D.U - cell D.out i * strip (n+2) D.out
  (t - gram (n+2) D.factor i) * 2^112 -
    quadratic n D.A D.start i + pad n D.current i * 2^224 -
    quadratic n D.B D.stop i - 2^287 * place i

def initial (n : ℕ) (D : Data) :=
  size (n+2) D.U && size (n+2) D.out &&
  decide (cell (D.start (n-1)) (n-1) < 0)

def shortTest (d n : ℕ) (D : Data) (i : ℕ) :=
  (if i < n then size (n+2) (D.A i) && size (n+2) (D.B i) &&
    size n (D.start i) && size n (D.stop i) && size n (D.current i) else true) &&
  size (n+2) (D.factor i) &&
  (if i < d then size d (D.clear i) && near d (2^173) (clearRow d D.current D.clear i)
    else true)

def test (d n : ℕ) (D : Data) (i : ℕ) :=
  shortTest d n D i && near (n+2) (2^274) (delta n D i)

end Theory.KitaevCut.Inset.Machine.StrictGain
