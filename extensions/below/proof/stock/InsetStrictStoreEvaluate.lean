import InsetStrictStorePacking

/-!
# One row of the displacement inequality

The matrix of the transition without its parity restriction is m.
The first multiplication computes a row of m X. The second multiplies
this row by the transpose of m, using the five groups of columns. Only
entries of the same parity can contribute to the displacement. A separate
test enforces zero entries of X between the two parities.
-/

set_option autoImplicit false
set_option exponentiation.threshold 1024
namespace Theory.KitaevCut.Inset.Machine.StrictStorage
open Guard

def raw (n : ℕ) (X : Rows) (k : ℕ) := lift (4*n+2) (2^173) (X k)
def scaleAdd (n : ℕ) (X : Rows) (z : ℤ) (k : ℕ) : ℤ :=
  if z = 0 then 0 else z * raw n X k

def first (n : ℕ) (X : Rows) (row : Address → ℤ) : ℤ :=
  total (fun k => scaleAdd n X (row (addr n k)) k) (4*n+2)

def biased (n bias : ℕ) (value : ℤ) : ℕ :=
  (value + (bias * ones n : ℕ)).toNat

def half (n : ℕ) (X : Rows) (row : Address → ℤ) : ℕ :=
  biased (4*n+2) (2^354) (first n X row)

def get (y j : ℕ) : ℤ := (lane y j : ℤ) - 2^354

def low (n : ℕ) (c : Table) (y : ℕ) : ℤ :=
  total (fun k => get y k * short n (c.L k) + get y (n+k) * short n (c.K k)) n

def high (n : ℕ) (c : Table) (y : ℕ) : ℤ :=
  total (fun k => get y (3*n+2+k) * short n (c.R k)) n

def middle (n : ℕ) (c : Table) (y : ℕ) : ℤ :=
  total (fun k => get y (2*n+k) * short n (c.R k) +
    get y (3*n+2+k) * short n (c.H k)) n +
  get y (3*n) * short n c.y + get y (3*n+1) * short n c.x

def pair (d : Source) (n y : ℕ) : ℤ :=
  total (fun k => get y (3*n+2+k) * delay d k) n

def both (d : Source) (n : ℕ) (c : Table) (y : ℕ) : ℤ :=
  low n c y + ((place n : ℤ) + place (3*n+2)) * high n c y +
  (place (2*n) : ℤ) * middle n c y +
  ((place (3*n) : ℤ) + place (3*n+1)) * pair d n y

def shift : ℤ := 2^480 / 10^26

def delta (d : Source) (n : ℕ) (c : Table) (X : Rows) (i : ℕ) : ℤ :=
  let l := addr n i
  both d n c (half n X (entry d l)) + last d l * short (4*n+2) c.endVec * 2^160 -
    raw n X i * 2^320 + shift * place i

def sizeTest (n x : ℕ) : Bool :=
  decide (x < place (4*n+2)) &&
  decide (x &&& ((base-2^174) * ones (4*n+2)) = 0)

def parityTest (mask x : ℕ) : Bool :=
  decide (x &&& ((base-1)*mask) = 2^173 * mask)

def nearTest (n mask : ℕ) (z : ℤ) : Bool :=
  decide (biased (4*n+2) (2^542+2^370) z &&& ((base-2^371)*mask) = 2^542 * mask)

def rowTest (d : Source) (n : ℕ) (c : Table) (X : Rows) (i : ℕ) : Bool :=
  let t := odd d.s (addr n i)
  sizeTest n (X i) && parityTest (select c (!t)) (X i) &&
  nearTest n (select c t) (delta d n c X i)

def energy (d : Source) (n : ℕ) (X : Rows) : ℤ :=
  let y := half n X (front d)
  total (fun k => get y k * front d (addr n k)) (4*n+2)

def energyTest (d : Source) (n : ℕ) (X : Rows) : Bool :=
  decide (energy d n X * 10^26 ≤ 59370^2 * 2^480)

end Theory.KitaevCut.Inset.Machine.StrictStorage
