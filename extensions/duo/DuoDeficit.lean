import DuoIdentity

/-!
# Counting paths below the product of two binomial rows
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Duo
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a r s t p q K x y α β d ξ η : ℝ}
variable {u v : Config n} {T : Finset (Fin (n+3))}

open Polynomial

def cell (f : Two) (i j : ℕ) := (f.coeff i).coeff j
def entry (n k : ℕ) := cell (color n k)
def bin2 (n k i j : ℕ) := 2^(n+2) * (n+3)^k * k.choose i * k.choose j

def row (n : ℕ) : Two := ((n+3 : ℕ):Two) * (1+X) * (1+C X)
def ceiling (n k : ℕ) := row n ^ k * ((2^(n+2):ℕ):Two)

noncomputable def lossPoly (n : ℕ) : ℕ → Two
  | 0 => 0
  | k+1 => row n * lossPoly n k + ((2^(n+2):ℕ):Two) * ends n k

theorem ceiling_coeff (n k i j : ℕ) :
    cell (ceiling n k) i j = bin2 n k i j := by
  have h : ceiling n k =
      ((2^(n+2) * (n+3)^k : ℕ):Two) * ((1+X)^k * C ((1+X)^k)) := by
    unfold ceiling row
    have hp (f g : Two) : (f*g)^k = f^k*g^k := mul_pow f g k
    rw [hp,hp]
    simp only [C_pow,C_add,C_1,Nat.cast_mul,Nat.cast_pow]
    ring
  rw [h,cell,coeff_natCast_mul,coeff_mul_C,coeff_one_add_X_pow,coeff_natCast_mul,
    coeff_natCast_mul,coeff_one_add_X_pow,bin2]
  simp only [Nat.cast_id,mul_assoc]

theorem missing (n k : ℕ) :
    ceiling n k = color n k + X * (C X * lossPoly n k) := by
  induction k with
  | zero => simp [ceiling,color_zero,lossPoly]
  | succ k ih =>
    have h : ceiling n (k+1) = row n * ceiling n k := by
      rw [ceiling,ceiling,pow_succ' (row n),mul_assoc]
    rw [h,ih,mul_add,lossPoly]
    have he : row n * color n k =
        color n (k+1) + ((2^(n+2):ℕ):Two)*(X * C X * ends n k) := balance_colors n k
    rw [he]
    ring

theorem missing_entry (n k i j : ℕ) :
    bin2 n k (i+1) (j+1) = entry n k (i+1) (j+1) + cell (lossPoly n k) i j := by
  rw [← ceiling_coeff,missing,entry,cell,cell,cell,coeff_add,coeff_add,coeff_X_mul,
    coeff_C_mul,coeff_X_mul]

theorem first_row (n k j : ℕ) :
    entry n k 0 j = bin2 n k 0 j := by
  rw [← ceiling_coeff,missing,entry,cell,cell,coeff_add,coeff_X_mul_zero,add_zero]

theorem first_column (n k i : ℕ) :
    entry n k i 0 = bin2 n k i 0 := by
  rw [← ceiling_coeff,missing,entry,cell,cell,coeff_add]
  cases i with
  | zero => rw [coeff_X_mul_zero,add_zero]
  | succ i => rw [coeff_X_mul,coeff_C_mul,coeff_add,coeff_X_mul_zero,add_zero]

theorem cell_bound (n k i j : ℕ) : entry n k i j ≤ bin2 n k i j := by
  obtain _|i := i
  · exact (first_row _ _ _).le
  obtain _|j := j
  · exact (first_column _ _ _).le
  rw [missing_entry]
  omega

end
end Theory.KitaevPauli.Ring.Duo
