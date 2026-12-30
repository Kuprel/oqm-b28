import InsetStrictGainRound

/-!
# Delays and branches of the real realization

Input coordinates end with s, r t and r z. The state keeps the
coordinates preceding t and z, including the scaled delays h/r and k/r.
-/
set_option autoImplicit false
set_option exponentiation.threshold 1024
namespace Theory.KitaevCut.Inset.Machine.StrictGain
open Machine.StrictStorage (eps)
open Finset
noncomputable section

variable {d n : ℕ} {α : Type}

def extend (x : Fin n → α) (a : α) : Fin (n+1) → α := Fin.snoc x a

theorem extend_last (x : Fin n → α) (a : α) : extend x a (Fin.last n) = a :=
  Fin.snoc_last _ _
theorem extend_old (x : Fin n → α) (a : α) (i : Fin n) : extend x a i.castSucc = x i :=
  Fin.snoc_castSucc _ _ _

def pair (v : C d) (x y : ℝ) : C (d+2) := extend (extend v x) y
def leading (v : C d) (h k s : ℝ) : C (d+3) := pair (extend v h) k s
def along (v : C d) (h s t z : ℝ) := pair (pair v h s) t z
def across (v : C d) (h k s t z : ℝ) := pair (leading v h k s) t z
def mirror (x : Fin n → C (n+2)) : Update n := fun j i => x i j

def inDir (n : ℕ) (r l : ℝ) := pair (extend (0 : C n) l) (-l/r) 0

namespace Exact

variable (x : Exact d) (r : ℝ)

def outL := across x.a (-2*r*x.mass) 0 0 0 0
def outR := along x.b 0 0 0 0

def matL (e : Bool) (k : Fin d) : C d := fun i => r*x.T e k i
def matR (e : Bool) (k : Fin d) : C d := fun i => r*x.T e i k

def AL : Fin (d+3) → C (d+3+2) :=
  extend (extend (extend
    (fun k => across (x.matL r false k) 0 0 0 0 0)
    0) (across 0 0 0 1 (-1/r) 0)) (across 0 0 0 0 1 0)

def BL : Fin (d+3) → C (d+3+2) :=
  extend (extend (extend
    (fun k => across (x.matL r true k)
       (-2*r^2*x.u k) (-2*r^2*x.b k) (r*(eps*(x.b k-x.q k))) (eps*x.q k) 0)
    (across 0 0 0 1 (-1/r) 0)) 0) (across 0 0 0 0 0 1)

def AR : Fin (d+2) → C (d+2+2) :=
  extend (extend
    (fun k => along (x.matR r false k) (-2*r^2*x.a k) 0 0 0)
    0) (along 0 0 0 1 0)

def extra (f : Bool) (k : Fin d) := if f then 2*x.a k else 0

def BR (f : Bool) : Fin (d+2) → C (d+2+2) :=
  extend (extend
    (fun k => along (x.matR r true k) 0
       (r*(eps*(x.p k-x.a k) - x.extra f k)) (-eps*x.p k + x.extra f k) 0)
    (along 0 0 1 (-1/r) 0)) (along 0 0 0 0 1)

end Exact

theorem signal_extend (v w : C d) (a b : ℝ) :
    signal (extend v a) (extend w b) = signal v w + b*a := by
  rw [signal,Fin.sum_univ_castSucc]
  simp only [extend_old,extend_last,signal]

theorem signal_pair (v w : C d) (a b c e : ℝ) :
    signal (pair v a b) (pair w c e) = signal v w + c*a + e*b := by
  rw [pair,pair,signal_extend,signal_extend]

theorem signal_nil (v : C d) : signal 0 v = 0 := by simp [signal]

theorem update_at (M : Fin n → C (n+2)) (x : C (n+2)) (i : Fin n) :
    update (mirror M) x i = signal (M i) x := rfl

theorem input_dir (v : C d) (r l s t z : ℝ) (hr : 0 < r) :
    signal (inDir d r l) (pair (extend v s) (r*t) (r*z)) = l*(s-t) := by
  rw [inDir,signal_pair,signal_extend,signal_nil]
  field_simp
  ring

theorem pair_drop (v : C d) (t z : ℝ) : (fun i : Fin d => pair v t z (Fin.castAdd 2 i)) = v := by
  ext i
  change extend (extend v t) z i.castSucc.castSucc = _
  rw [extend_old,extend_old]

end
end Theory.KitaevCut.Inset.Machine.StrictGain
