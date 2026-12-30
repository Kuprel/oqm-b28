import InsetVaultTest

/-!
# Integer tests for the truncated left multiplier

One state at a node contains the analysis and synthesis variables. The
input carries a scalar, the two child analyses, and the current synthesis.
All three transitions share a single scale.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Theory.KitaevCut.Inset.Machine.Odd
open Guard Shell Matrix KitaevCheck Vault

structure Pieces where
  pot : Rect
  root : Rect
  left : Rect
  right : Rect
  init : Rect
  rP : Rect
  lQ : Rect
  vQ : Rect
  iP : Rect
  bulk : Rect
  bound : Rect
  fbulk : Rect
  fbound : Rect

def u : ℕ := 2^80
def t (s : Side) : ℕ := s.unit * u
def f (s : Side) : ℕ := t s * (u * t s)
def tally (n : ℕ) := 2*n+1+n

def rows2 (k : ℕ) (X Y : Rect) : Rect :=
  fun i j => if i < k then X i j else Y (i-k) j

def cols2 (k : ℕ) (X Y : Rect) : Rect :=
  fun i j => if j < k then X i j else Y i (j-k)

def turn (X : Rect) : Rect := fun i j => X j i

def times (n : ℕ) (X Y : Rect) : Rect :=
  fun i j => mm n X Y i j + mm n (fun a b => X a (n+b)) (fun a b => Y (n+a) b) i j

def ident (s : Side) : Rect := fun i j => if i=j then t s else 0
def y (s : Side) : Rect := fun i j => s.weight j i * s.unit
def act (s : Side) (c : Bool) : Rect := fun i j => s.trans c j i * u

def select (n : ℕ) (c : Bool) (Z : Rect) : Rect :=
  if c then cols2 (n+1) 0 Z else cols2 1 0 (cols2 n Z 0)

def hub (n : ℕ) (s : Side) : Rect :=
  rows2 n (cols2 (2*n+1) (fun i j => port n s i j * u) 0)
    (cols2 (2*n+1) 0 (ident s))

def limb (n : ℕ) (s : Side) (c : Bool) : Rect :=
  rows2 n (cols2 (2*n+1) (select n c (ident s)) 0)
    (cols2 (2*n+1) (select n c (y s)) (act s c))

def output (n : ℕ) (s : Side) : Rect :=
  rows2 n 0 (cols2 n 0 (fun i j => s.seed i * s.seed j * u))

def cost (n : ℕ) (s : Side) (w : Pieces) : Rect :=
  fun i j => w.pot i j + output n s i j

def loss (s : Side) : Rect :=
  fun i j => if i=0 ∧ j=0 then (t s * ((2^76:ℕ)*t s):ℕ) else 0

def pin (s : Side) : Rect :=
  fun i j => if i=s.vacuum ∧ j=s.vacuum then 4 * (f s:ℤ) else 0

def node (n : ℕ) (s : Side) (w : Pieces) : Rect := fun i j =>
  times n (turn w.left) w.lQ i j + times n (turn w.right) w.vQ i j -
    times n (turn w.root) w.rP i j - loss s i j

def start (n : ℕ) (s : Side) (w : Pieces) : Rect := fun i j =>
  times n (turn w.init) w.iP i j + pin s i j

structure Correct (n : ℕ) (s : Side) (w : Pieces) : Prop where
  root : cmp (2*n) (tally n) (hub n s) w.root
  left : cmp (2*n) (tally n) (limb n s false) w.left
  right : cmp (2*n) (tally n) (limb n s true) w.right
  init : cmp (2*n) n (rows2 n (ident s) (y s)) w.init
  rP : cmp (2*n) (tally n) (times n w.pot w.root) w.rP
  lQ : cmp (2*n) (tally n) (times n (cost n s w) w.left) w.lQ
  vQ : cmp (2*n) (tally n) (times n (cost n s w) w.right) w.vQ
  iP : cmp (2*n) n (times n w.pot w.init) w.iP
  bulk : cmp (tally n) (tally n) (node n s w) w.bulk
  bound : cmp n n (start n s w) w.bound
  fbulk : tests (tally n) w.bulk w.fbulk (f s) (tally n)
  fbound : tests n w.bound w.fbound (f s) n

end Theory.KitaevCut.Inset.Machine.Odd
