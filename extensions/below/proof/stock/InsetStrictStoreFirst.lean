import InsetStrictStoreBoth

/-!
# Decoding mX without carries
-/

set_option autoImplicit false
set_option exponentiation.threshold 1024
namespace Theory.KitaevCut.Inset.Machine.StrictStorage
open Finset Guard

structure RowsValid (d : Source) (n : ℕ) (c : Table) (X : Rows) : Prop extends Valid d n c where
  dim : 4*n+2 ≤ 2^13
  test : ∀ i < 4*n+2, rowTest d n c X i = true

def product (n : ℕ) (X : Rows) (r : Address → ℤ) (j : ℕ) : ℤ :=
  ∑ k ∈ range (4*n+2), r (addr n k) * coeff X k j

def Limited (n : ℕ) (r : Address → ℤ) :=
  ∀ k < 4*n+2, |r (addr n k)| ≤ 2^167

variable {d : Source} {n i j : ℕ} {c : Table} {X : Rows}

theorem RowsValid.tests (h : RowsValid d n c X) (hi : i < 4*n+2) :
    (sizeTest n (X i) = true ∧
      parityTest (select c (!odd d.s (addr n i))) (X i) = true) ∧
    nearTest n (select c (odd d.s (addr n i))) (delta d n c X i) = true := by
  have t := h.test i hi
  simpa only [StrictStorage.rowTest,Bool.and_eq_true] using t

theorem RowsValid.size (h : RowsValid d n c X) (hi : i < 4*n+2) (hj : j < 4*n+2) :
    |coeff X i j| ≤ 2^173 := size_ok (h.tests hi).1.1 hj

theorem RowsValid.parity (h : RowsValid d n c X) (hi : i < 4*n+2) (hj : j < 4*n+2)
    (hne : odd d.s (addr n i) ≠ odd d.s (addr n j)) : coeff X i j = 0 := by
  apply parity_ok (h.tests hi).1.2 hj
  have he : (!odd d.s (addr n i)) = odd d.s (addr n j) := by
    cases ht : odd d.s (addr n i) <;> cases he : odd d.s (addr n j) <;> simp_all
  rw [he]
  exact h.mask hj

theorem RowsValid.raw (h : RowsValid d n c X) (hi : i < 4*n+2) :
    StrictStorage.raw n X i = weigh (4*n+2) (coeff X i) := by
  have v := (h.tests hi).1.1
  simp only [sizeTest,Bool.and_eq_true,decide_eq_true_eq] at v
  rw [StrictStorage.raw,signed _ v.1]
  apply congrArg (weigh _)
  funext j
  simp [coeff]

theorem RowsValid.first (h : RowsValid d n c X) (r : Address → ℤ) :
    StrictStorage.first n X r = weigh (4*n+2) (product n X r) := by
  rw [StrictStorage.first,total_eq]
  have eq (z : ℤ) (k : ℕ) : scaleAdd n X z k = z * StrictStorage.raw n X k := by
    unfold scaleAdd
    split
    · simp_all
    · rfl
  simp only [eq]
  exact weave (4*n+2) (4*n+2) (fun k => r (addr n k)) (fun j k => coeff X k j)
    (StrictStorage.raw n X) (fun _ hk => h.raw hk)

theorem sum_abs_limit {m : ℕ} {f : ℕ → ℤ} {a : ℤ}
    (hm : m ≤ 2^13) (ha : 0 ≤ a) (hf : ∀ k < m, |f k| ≤ a) :
    |∑ k ∈ range m, f k| ≤ 2^13 * a := by
  calc
    _ ≤ ∑ k ∈ range m, |f k| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ range m, a := sum_le_sum (fun k h => hf k (mem_range.mp h))
    _ = (m:ℤ) * a := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hm) ha

variable {r : Address → ℤ}

theorem RowsValid.bound (h : RowsValid d n c X) (hr : Limited n r) (hj : j < 4*n+2) :
    |product n X r j| ≤ 2^353 := by
  rw [product,show (2:ℤ)^353 = 2^13 * (2^167 * 2^173) by decide]
  apply sum_abs_limit h.dim (by decide)
  intro k hk
  rw [abs_mul]
  exact mul_le_mul (hr k hk) (h.size hk hj) (abs_nonneg _) (by decide)

theorem RowsValid.get (h : RowsValid d n c X) (hr : Limited n r) (hj : j < 4*n+2) :
    StrictStorage.get (half n X r) j = product n X r j := by
  rw [StrictStorage.get,half,h.first]
  have he := take_signed (f := product n X r) (b := 2^354) (by
    intro k hk
    have h₁ := abs_le.mp (h.bound hr hk)
    norm_num [base]
    omega) hj
  rw [he]
  norm_num

end Theory.KitaevCut.Inset.Machine.StrictStorage
