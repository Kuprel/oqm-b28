import GreenTableRows

/-!
# Unsigned matrix coefficients and row sums
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevPauli.Ring.GreenTable
open Survival UnsolvedTargets GreenRows
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology
noncomputable section

variable {m n i j k N r s : ℕ} {a b t c p q K h z x y w d M θ α β δ η ε L : ℝ} {l : ℕ}

open Theory.KitaevCut.PackedCut

abbrev Sq (k : ℕ) := Fin k → Fin k → ℤ
abbrev NatSq (k : ℕ) := Fin k → Fin k → ℕ

def val (s x i : ℕ) : ℤ := ↑(dig s x i)
def vec (s : ℕ) (U : NatSq k) (i : ℕ) : Sq k := fun a b => val s (U a b) i
def prev (C : ℕ → Sq k) : ℕ → Sq k
  | 0 => fun _ _ => 0
  | i+1 => C i

def cast (C : ℕ → Sq k) (i : ℕ) := matrix (C i)
def scalar (P : ℕ → ℤ) (i : ℕ) : ℝ := ↑(P i)

theorem cast_prev (C : ℕ → Sq k) (i : ℕ) : cast (prev C) i = shift (cast C) i := by
  cases i with
  | zero => ext; simp [cast,prev,matrix,shift]
  | succ i => rfl

theorem val_bound {x : ℕ} (hb : 2*2^r < 2^s)
    (hc : small s r (m+1) x = true) (hi : i ≤ m) : |val s x i| ≤ (↑(2*2^r:ℕ):ℤ) := by
  rw [val,abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast ((small_true hb hc).2 _ (Nat.lt_succ_of_le hi)).le

theorem val_sum {x : ℕ} (hb : 2*2^r < 2^s) (hc : small s r (m+1) x = true) :
    (∑ i ∈ Finset.range (m+1), ((2:ℝ)^s)^i * (val s x i:ℝ)) = ↑x := by
  have e := unpack x (m+1) (small_true hb hc).1
  conv => rhs; rw [← e]
  rw [pk]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [val,pow_mul]
  push_cast
  ring

theorem vec_sum {U : NatSq k} (hb : 2*2^r < 2^s)
    (hc : ∀ a b, small s r (m+1) (U a b) = true) :
    series m (cast (vec s U)) (2^s) = matrix (fun a b => ↑(U a b)) := by
  ext a b
  simp only [series,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,cast,vec,matrix,
    Matrix.of_apply]
  rw [val_sum hb (hc a b)]
  simp

def mult (X Y : Sq k) (a b : Fin k) : ℤ := sumFin fun j => X a j * Y j b

theorem cast_mult (X Y : Sq k) (a b : Fin k) :
    (mult X Y a b : ℝ) = (matrix X * matrix Y) a b := by
  simp only [mult,sumFin_eq,Int.cast_sum,Int.cast_mul,Matrix.mul_apply,matrix,Matrix.of_apply]

def size (X : Sq k) (a : Fin k) : ℤ := sumFin fun j => |X a j|

theorem mult_bound (X Y : Sq k) {u : ℤ} (h : ∀ j l, |Y j l| ≤ u) (a b : Fin k) :
    |mult X Y a b| ≤ size X a * u := by
  rw [mult,size,sumFin_eq,sumFin_eq,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h i b) (abs_nonneg _)

end
end Theory.KitaevPauli.Ring.GreenTable
