import InsetStrictZeroCoeffs

/-!
# Integer coefficients for the five residual blocks

The control vectors and the first and last vectors use scale 2^232.
One application of the odd transition doubles the exponent. The
coefficients of the residual model are then rounded down to scale 2^160.
-/

set_option autoImplicit false
set_option exponentiation.threshold 1024
namespace Theory.KitaevCut.Inset.Machine.StrictStorage
open Guard StrictRun KitaevCheck

inductive Part (α : Type)
  | A (k : α)
  | B (k : α)
  | C (k : α)
  | Y
  | X
  | F (k : α)
  deriving DecidableEq

abbrev Address := Part ℕ

def addr (n i : ℕ) : Address :=
  if i < n then .A i else
  if i < 2*n then .B (i-n) else
  if i < 3*n then .C (i-2*n) else
  if i = 3*n then .Y else
  if i = 3*n+1 then .X else .F (i-(3*n+2))

def odd (s : Dyadic.Data) : Address → Bool
  | .A i | .B i | .C i => s.odd i
  | .Y => false
  | .X => true
  | .F i => !s.odd i

structure Aux where
  u : ℕ
  v : ℕ
  w : ℕ

structure Source where
  s : Dyadic.Data
  t : Trial
  aux : Aux

def wide (x i : ℕ) : ℤ := (((x >>> (496*i)) % (2^496) : ℕ) : ℤ) - 2^495

def a (d : Source) (i : ℕ) : ℤ :=
  (12766 * 2^316 * d.s.selected d.s.initial i) / (200000 * d.t.mass)

def b (d : Source) (i : ℕ) : ℤ := 2^148 * d.s.selected d.s.terminal i
def p (d : Source) (i : ℕ) : ℤ := coeff d.t.row i
def q (d : Source) (i : ℕ) : ℤ := coeff d.t.col i
def u (d : Source) (i : ℕ) : ℤ := wide d.aux.u i
def v (d : Source) (i : ℕ) : ℤ := wide d.aux.v i
def w (d : Source) (i : ℕ) : ℤ := wide d.aux.w i
def trans (d : Source) (i j : ℕ) : ℤ := 2^148 * Dyadic.digit (d.s.rows i) j
def change (d : Source) (i j : ℕ) : ℤ :=
  if d.s.odd i = d.s.odd j then 0 else trans d i j

def auxTest (d : Source) (n i : ℕ) : Bool :=
  decide (u d i = total (fun k => change d i k * b d k) n) &&
  decide (v d i = total (fun k => change d i k * q d k) n) &&
  decide (w d i = total (fun k => p d k * change d k i) n) &&
  ((!d.s.odd i) || (decide (p d i = 0) && decide (q d i = 0))) &&
  (d.s.odd i || decide (u d i = 0))

def front (d : Source) : Address → ℤ
  | .A i | .C i => a d i / 2^72
  | .B i => (212766 * a d i) / (100000 * 2^72)
  | .Y => (12766 * 2^160) / 200000
  | .X => 0
  | .F i => (-12766 * w d i) / (100000 * 2^304)

def last (d : Source) : Address → ℤ
  | .C i => (200000 * u d i + 12766 * v d i) / (100000 * 2^304)
  | .X => -2 * 2^160
  | .F i => b d i / 2^72
  | _ => 0

def R (d : Source) (i j : ℕ) : ℤ := (81 * trans d i j) / (80 * 2^72)
def L (d : Source) (i j : ℕ) : ℤ :=
  if d.s.odd i = d.s.odd j then R d i j else (-81 * trans d i j) / (80 * 2^72)
def K (d : Source) (i j : ℕ) : ℤ :=
  ((if d.s.odd i = d.s.odd j then 12766 else -212766) * 81 * trans d i j) /
    (8000000 * 2^72)
def H (d : Source) (i j : ℕ) : ℤ :=
  (81 * 12766 * (b d i * p d j - q d i * a d j)) / (8000000 * 2^304)
def cy (d : Source) (i : ℕ) : ℤ := (81 * u d i) / (80 * 2^304)
def cx (d : Source) (i : ℕ) : ℤ := (81 * b d i) / (80 * 2^72)
def delay (d : Source) (i : ℕ) : ℤ := (-162 * a d i) / (80 * 2^72)

def entry (d : Source) : Address → Address → ℤ
  | .A i, .A j => L d i j
  | .A i, .B j => K d i j
  | .B i, .F j | .C i, .C j | .F i, .F j => R d i j
  | .C i, .Y => cy d i
  | .C i, .X => cx d i
  | .C i, .F j => H d i j
  | .Y, .F j | .X, .F j => delay d j
  | _, _ => 0

end Theory.KitaevCut.Inset.Machine.StrictStorage
