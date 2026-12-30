import InsetIronRange
import InsetGuardRepresent

/-!
# Row certificates

A board exposes a scalar function for the mathematics and a packed
row for the kernel. The two functions are related only by a proved
equality. The cap is a uniform bound on the absolute scalar values.
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option exponentiation.threshold 2048
namespace Theory.KitaevCut.Inset.Machine.Iron
open Finset KitaevCheck

structure Board where
  cell : ℕ → ℕ → ℤ
  row : ℕ → ℤ
  cap : ℕ

namespace Board
variable {m n k r : ℕ} {A B : Board}

structure Fits (m n : ℕ) (A : Board) : Prop where
  packed : ∀ i < m, A.row i = pack n (A.cell i)
  limit : ∀ i < m, ∀ j < n, |A.cell i j| ≤ (A.cap:ℤ)

def raw (n r : ℕ) (X : Guard.Rows) : Board where
  cell i j := (digit (X i) j:ℤ)-r
  row i := (X i:ℤ)-(r:ℤ)*rep n
  cap := r

def checkRaw (n r : ℕ) (X : Guard.Rows) (i : ℕ) := valid n (2*r-1) (X i)

theorem Fits.raw_of {X : Guard.Rows} (h : ∀ i < m, checkRaw n r X i = true)
    (hr : 2*r ≤ radix) : Fits m n (raw n r X) := by
  refine ⟨fun i hi => ?_,fun i hi j hj => ?_⟩
  · have hn := h i hi
    simp only [checkRaw,valid,Bool.and_eq_true,decide_eq_true_eq] at hn
    simp only [raw,pack_sub,pack_const,packed_digits hn.1]
  · have hb := range_ok (by have : 0 < radix := (by decide); omega : 2*r-1 < radix) (h i hi) j hj
    rw [abs_le]
    simp only [raw]
    omega

def zero : Board := ⟨fun _ _ => 0,fun _ => 0,0⟩

theorem Fits.zero_fit (m n : ℕ) : Fits m n zero := by
  constructor <;> simp [zero,pack]

def scale (c : ℤ) (A : Board) : Board where
  cell i j := c * A.cell i j
  row i := c * A.row i
  cap := c.natAbs * A.cap

theorem Fits.scale_by (ha : Fits m n A) (c : ℤ) : Fits m n (A.scale c) := by
  refine ⟨fun i hi => ?_,fun i hi j hj => ?_⟩
  · simp only [scale,ha.packed i hi,pack_mul]
  · simp only [scale,abs_mul,Nat.cast_mul,Int.natCast_natAbs]
    exact mul_le_mul_of_nonneg_left (ha.limit i hi j hj) (abs_nonneg _)

def add (A B : Board) : Board where
  cell i j := A.cell i j + B.cell i j
  row i := A.row i + B.row i
  cap := A.cap + B.cap

theorem Fits.plus (ha : Fits m n A) (hb : Fits m n B) : Fits m n (A.add B) := by
  refine ⟨fun i hi => ?_,fun i hi j hj => ?_⟩
  · simp only [add,ha.packed i hi,hb.packed i hi,pack_add]
  · simp only [add,Nat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add (ha.limit i hi j hj) (hb.limit i hi j hj))

def sub (A B : Board) : Board where
  cell i j := A.cell i j - B.cell i j
  row i := A.row i - B.row i
  cap := A.cap + B.cap

theorem Fits.minus (ha : Fits m n A) (hb : Fits m n B) : Fits m n (A.sub B) := by
  refine ⟨fun i hi => ?_,fun i hi j hj => ?_⟩
  · simp only [sub,ha.packed i hi,hb.packed i hi,pack_sub]
  · simp only [sub,Nat.cast_add]
    exact (abs_sub _ _).trans (add_le_add (ha.limit i hi j hj) (hb.limit i hi j hj))

def select (A : Board) (p : ℕ → ℕ) : Board where
  cell i := A.cell (p i)
  row i := A.row (p i)
  cap := A.cap

theorem Fits.selected (ha : Fits m n A) {p : ℕ → ℕ} (hp : ∀ i < k, p i < m) :
    Fits k n (A.select p) :=
  ⟨fun i hi => ha.packed _ (hp i hi),fun i hi => ha.limit _ (hp i hi)⟩

def check (A : Board) (n r i : ℕ) := tight n r (A.row i)

theorem Fits.checked (ha : Fits m n A) (hr : 0 < r) (hs : 4*r ≤ radix)
    (hc : 4*A.cap ≤ radix) (h : ∀ i < m, A.check n r i = true) :
    ∀ i < m, ∀ j < n, |A.cell i j| ≤ (r:ℤ) := by
  intro i hi
  have he := h i hi
  rw [check,ha.packed i hi] at he
  exact tight_ok hr hs (fun j hj => by have := ha.limit i hi j hj; omega) he

end Board
end Theory.KitaevCut.Inset.Machine.Iron
