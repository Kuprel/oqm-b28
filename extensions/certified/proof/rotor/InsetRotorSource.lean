import InsetRotorCoeff

/-!
# The two orientations of the short rational series

The first 83 states carry the supplied series, followed by five
terminal states. The extra coordinates on the left carry the
subtracted multiplier. The state at position 87 reads the empty word.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 4096
namespace Theory.KitaevCut.Inset.Machine.Iron

structure Rotor where
  v : Gain.Short
  s : Shell.Side
  left : Bool
  num : ℕ
  den : ℕ
  upper : 0 < num
  lower : 0 < den
  q : ℕ → ℤ
  unit : ℕ
  pos : 0 < unit

namespace Rotor
open Coef
open Guard (total)

def eps : Coef := ⟨12943,100000,by decide⟩
def fee (a : Rotor) : Coef := ⟨if a.num = 4047 then 302 else 425,1000000,by decide⟩
def tax (a : Rotor) : ℕ := if a.num = 4047 then 432 else 565
def signL (left : Bool) : ℤ := if left then -1 else 1
def vacuum (left : Bool) : ℕ := if left then 25 else 0
def single (left : Bool) : ℕ := if left then 1 else 2
def strip (left : Bool) : ℕ := if left then 6 else 15
def final (left : Bool) : ℕ := if left then 7 else 16
def choices (l : Bool) := if l then 26 else 38
def more (l : Bool) := if l then 26 else 0
def r (a : Rotor) : Coef := ⟨a.num,a.den,a.lower⟩
def reci (a : Rotor) : Coef := ⟨a.den,a.num,a.upper⟩

variable (a : Rotor)

def origin (i : ℕ) : ℤ :=
  a.v.s.selected (if a.left then a.v.s.initial else a.v.s.terminal) i
def stop (i : ℕ) : ℤ :=
  a.v.s.selected (if a.left then a.v.s.terminal else a.v.s.initial) i
def move (d : Bool) (i j : ℕ) : ℤ :=
  if (a.v.s.odd i ^^ a.v.s.odd j) = d then
    if a.left then Dyadic.digit (a.v.s.rows i) j else Dyadic.digit (a.v.s.rows j) i
  else 0
def balance (i : ℕ) := decide
  (2^84 * a.q i = a.stop i * a.unit + total (fun j => a.move false i j * a.q j) 83)

def tail (i : ℕ) : Coef := ⟨a.q i,a.unit,a.pos⟩
def first (i : ℕ) := dbl (total (fun j => a.move true i j * a.stop j) 83)

def grade (i : ℕ) :=
  if i < 83 then a.v.s.odd i else
  if i < 88 then (i == 83 || i == 85) else a.s.odd (i-88)

def start (i : ℕ) : Coef :=
  if i < 83 then bit (a.origin i) else
  if i = 84 then (if a.left then dbl (a.v.s.tally 83) else int 1) else
  if i = 87 then int 1 else
  if i < 88 then int 0 else int (a.s.seed (i-88))

def exit (d : Bool) (i j : ℕ) : Coef :=
  if i = 83 then (if d then a.r.times (bit (a.stop j)) else int 0) else
  if i = 84 then
    if a.left then (if d then a.r.times (a.first j) else int 0)
    else (if d then int 0 else a.r.times (bit (a.stop j)))
  else if i = 85 then (if d then a.r.times (eps.times (a.tail j)) else int 0)
  else int 0

def link (d : Bool) (i j : ℕ) : Coef :=
  if i = 85 then
    if d then (if j = 84 then a.r.times (int (-2*signL a.left)) else int 0)
    else (if a.left && j == 83 then a.r.times (int 2) else int 0)
  else if i = 86 ∧ a.left = false ∧ d = true ∧ j = 83 then int 1
  else int 0

def auxStep (d : Bool) (i j : ℕ) : Coef :=
  if i < 83 then
    (if j < 83 then a.r.times (bit (a.move d j i)) else int 0)
  else if i < 88 then
    (if j < 83 then a.exit d i j else a.link d i j)
  else if j < 88 then int 0 else
    ⟨a.s.trans d (i-88) (j-88),max a.s.unit 1,by omega⟩

def valAt (k i : ℕ) (v : Coef) := if i = k then v else int 0

def read (i j : ℕ) : Coef :=
  if j < 83 then int 0 else
  if j = 83 then valAt (strip a.left) i ((int (-signL a.left)).times eps) else
  if j = 85 then valAt (vacuum a.left) i (int (signL a.left)) else
  if j = 86 then (if a.left then int 0 else valAt (single a.left) i (int (-2))) else
  if j = 87 then
    (valAt (final a.left) i ((int (signL a.left)).times (eps.times a.reci))).plus
      (if a.left then int 0 else valAt (single a.left) i ((int 2).times a.reci))
  else if j < 88 then int 0
  else a.fee.times ⟨-a.s.weight i (j-88),2^80,by decide⟩

end Rotor
end Theory.KitaevCut.Inset.Machine.Iron
