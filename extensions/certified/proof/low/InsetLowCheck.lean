import InsetHoldEnergy
import InsetVaultGrade

/-!
# Entrywise checks against the rational boundary bases

The port matrix, the transfer coefficients and the multipliers are
compared with one common integer source. In particular the low port
coefficients in the positive matrix tests and the ones in the linear
systems are checked against each other.
-/
set_option autoImplicit false
set_option maxRecDepth 3000
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 4096
namespace Theory.KitaevCut.Inset.Machine.Iron
open Board
open Guard (Rows)
open KitaevCheck
open Metal

def accurate (x : ℤ) (q : ℕ) (y : ℤ) := decide (|x*scale-y*q| ≤ 2*q)

theorem accurate.real {x y : ℤ} {q : ℕ} (hq : 0 < q) (h : accurate x q y = true) :
    |(x:ℝ)/q - (y:ℝ)/scale| ≤ 1/2^223 := by
  have hh : |x*(scale:ℤ)-y*q| ≤ 2*(q:ℤ) := of_decide_eq_true h
  have ht : |(x:ℝ)*scale-y*q| ≤ 2*(q:ℝ) := by exact_mod_cast hh
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hs : 0 < (scale:ℝ) := by exact_mod_cast scale_pos
  rw [div_sub_div _ _ hq'.ne' hs.ne',abs_div,abs_of_pos (mul_pos hq' hs)]
  apply (div_le_iff₀ (mul_pos hq' hs)).2
  convert ht.trans (show 2*(q:ℝ) ≤ 1/2^223 * ((q:ℝ)*scale) by rw [mul_left_comm]; norm_num [scale]; linarith) using 3; ring

structure Low where
  Y : Rows
  b : Rows

namespace Low
variable (f : Low) (s : Shell.Side) (z : Shell.Rect) (n : ℕ) (u : Storage) (c : Relay)

def delta : Shell.Rect := fun _ _ => 0
def withZ (s : Shell.Side) (z : Shell.Rect) : Shell.Side := {s with weight := z}
def trans (d : Bool) (i j : ℕ) :=
  accurate (s.trans d i j) s.unit ((slab n (c.A d)).cell i j) &&
    decide ((u.root n).cell i (1 + (if d then 1 else 0)*n+j) = (slab n (c.A d)).cell i j)

def value (i j : ℕ) :=
  decide ((slab n f.Y).cell i j = s.weight i j * (2:ℤ)^144) &&
  decide ((u.cost n).cell i j = (s.weight i j + z i j) * (2:ℤ)^144)

/-- Sum of the absolute integer numerators in the indicated column. -/
def total (s : Shell.Side) (j : ℕ) : ℕ → ℤ
  | 0 => 0
  | k+1 => total s j k + |s.weight k j|

def test (i : ℕ) :=
  clipped n (2^230) f.Y i && clipped 1 (2^225) f.b i &&
  checkRaw n radius (c.A false) i && checkRaw n radius (c.A true) i &&
  decide ((slab 1 f.b).cell i 0 = s.seed i * (scale:ℤ)) &&
  decide ((u.root n).cell i 0 = (slab 1 f.b).cell i 0) &&
  every (fun j => trans s n u c false i j && trans s n u c true i j &&
    f.value s z n u i j) n && decide (total s i n ≤ 128*2^80)

structure Checked : Prop where
  unit : 0 < s.unit
  rows : ∀ i < n, f.test s z n u c i = true

end Low
end Theory.KitaevCut.Inset.Machine.Iron
