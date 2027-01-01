import LaneDiagonal

/-!
# A complete row at once, exactly over the integers
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Lane
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Splice ConeTest
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

def product (a d : ℤ) (n : ℕ) (Y : Cube n → ℕ) (i : Cube n) : ℕ :=
  (pack n (fun _ => (bias:ℤ)) + applyInt a d n (fun j => (Y j:ℤ)) i).toNat

theorem product_entry {a d : ℤ} (ha : |a| ≤ 174) (hd : |d| ≤ 1000)
    (hn : n ≤ 255) (Y : Cube n → ℕ) (x : Cube n → Cube n → ℤ)
    (he : ∀ i, (Y i:ℤ) = pack n (x i)) (hx : ∀ i j, |x i j| ≤ 10000000000000)
    (i j : Cube n) :
    (digit n (product a d n Y i) j:ℤ) =
      (bias:ℤ) + applyInt a d n (fun p => x p j) i := by
  unfold product
  simp_rw [he]
  rw [packed_product,← pack_add]
  exact recover _ (fun q => shifted ha hd hn (fun p => x p q) (fun p => hx p q) i) j

theorem direction_entry (hn : n ≤ 255) (i j : Cube n) :
    (digit n (product 1 0 n (pulse n) i) j:ℤ) =
      (bias:ℤ) + 10000000000000 * applyInt 1 0 n (basis j) i := by
  have h (p q : Cube n) : |delta p q| ≤ 10000000000000 := by
    unfold delta
    split <;> norm_num
  rw [product_entry (by norm_num) (by norm_num) hn _ delta (pulse_eq n) h,delta_col,delta_mul]

def decode (Y : Cube n → ℕ) : Data n := fun i => digit n (Y i)

def Compact (Y : Cube n → ℕ) :=
  (∀ i, Y i < size n) ∧ ∀ i j, decode Y i j ≤ 10000000000000

theorem endpoint_entry {a : ℕ} (ha : a ≤ 174) (hn : n ≤ 255)
    {Y : Cube n → ℕ} (hy : Compact Y) (i j : Cube n) :
    (digit n (product a 1000 n Y i) j:ℤ) =
      (bias:ℤ) + applyInt a 1000 n (column (decode Y) j) i := by
  have he (i : Cube n) : (Y i:ℤ) = pack n (fun j => (decode Y i j:ℤ)) :=
    (restore (hy.1 i)).symm
  have hh (i j : Cube n) : |(decode Y i j:ℤ)| ≤ 10000000000000 := by
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast hy.2 i j
  exact product_entry (by rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact_mod_cast ha)
    (by norm_num) hn Y (fun p q => (decode Y p q:ℤ)) he hh i j

end
end Theory.KitaevCut.Lane
