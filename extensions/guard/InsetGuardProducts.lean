import InsetGuardRepresent

/-!
# Reconstructing a complete transition product

The polynomial identity is checked over the integers. The size
estimate below prevents a carry into the next coefficient.
-/

set_option autoImplicit false
set_option exponentiation.threshold 512
namespace Theory.KitaevCut.Inset.Machine.Guard
open Finset

variable {s : Dyadic.Data} {n : ℕ} {L T D U : Rows} {i : ℕ}

def prod (s : Dyadic.Data) (n : ℕ) (L : Rows) (i k : ℕ) : ℤ :=
  ∑ j ∈ range n, Dyadic.digit (s.rows i) j * elem (L j) k

theorem digit_bd (w k : ℕ) : |Dyadic.digit w k| ≤ 2^95 := by
  rw [abs_le]
  unfold Dyadic.digit
  have h := Nat.mod_lt (w >>> (96*k)) (show 0 < 79228162514264337593543950336 by decide)
  norm_num
  omega

theorem prod_small (hn : n ≤ 2048) (r : ∀ j < n, Ready s n L T j) (k : ℕ)
    (hk : k < n) : |prod s n L i k| < (bias:ℤ) := by
  unfold prod
  apply lt_of_le_of_lt (abs_sum_le_sum_abs _ _)
  apply lt_of_le_of_lt (b := ∑ _j ∈ range n, (2^95 * 2^25 : ℤ))
  · apply sum_le_sum
    intro j hj
    rw [abs_mul]
    exact mul_le_mul (digit_bd _ _) ((r j (mem_range.mp hj)).small k hk)
      (abs_nonneg _) (by positivity)
  · rw [sum_const,card_range,nsmul_eq_mul]
    unfold bias
    norm_num
    omega

theorem summed {f : ℕ → ℕ → ℤ}
    (h : ∀ j < n, Sums n (L j) (f j))
    (test : productTest s n L D i = true) :
    Sums n (D i) (fun k => ∑ j ∈ range n, Dyadic.digit (s.rows i) j * f j k) := by
  simp only [productTest,decide_eq_true_eq,total_eq] at test
  unfold Sums
  rw [test]
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [show (L j : ℤ) - center n = _ from h j (mem_range.mp hj), Finset.mul_sum]
  apply sum_congr rfl
  intro k _
  ring

theorem product_packed (hn : n ≤ 2048) (r : ∀ j < n, Ready s n L T j)
    (fwd : productTest s n L D i = true) (rev : productTest s n T U i = true) :
    Packed n (D i) (U i) (prod s n L i) :=
  ⟨summed (f := fun j => elem (L j)) (fun j hj => (r j hj).packed.fwd) fwd,
   summed (f := fun j k => elem (L j) (n-1-k)) (fun j hj => (r j hj).packed.rev) rev,
   prod_small hn r⟩

end Theory.KitaevCut.Inset.Machine.Guard
