import InsetGuardProducts

/-!
# From the row checks to all exact Gram inequalities
-/

set_option autoImplicit false
set_option exponentiation.threshold 512
namespace Theory.KitaevCut.Inset.Machine.Guard
open Finset KitaevCheck

structure Accepted (s : Dyadic.Data) (n : ℕ) (V : Proposal) : Prop where
  positive : 0 < n
  size : n ≤ 2048
  rows : ∀ i < n, rowTest s n V i = true

variable {s : Dyadic.Data} {n : ℕ} {V : Proposal} {i j : ℕ}

theorem Accepted.facts (h : Accepted s n V) (hi : i < n) :
    ((Ready s n V.fwd V.rev i ∧ productTest s n V.fwd V.out i = true) ∧
      productTest s n V.rev V.back i = true) ∧
      gramTest s n V.fwd V.rev V.out V.back i = true := by
  have t := h.rows i hi
  simp only [rowTest,Bool.and_eq_true] at t
  exact ⟨⟨⟨ready t.1.1.1,t.1.1.2⟩,t.1.2⟩,t.2⟩

theorem Accepted.input (h : Accepted s n V) (hi : i < n) : Ready s n V.fwd V.rev i :=
  (h.facts hi).1.1.1

theorem Accepted.result (h : Accepted s n V) (hi : i < n) :
    Packed n (V.out i) (V.back i) (prod s n V.fwd i) :=
  product_packed h.size (fun _ hj => h.input hj) (h.facts hi).1.1.2 (h.facts hi).1.2

def intGram (n : ℕ) (f : ℕ → ℕ → ℤ) (i j : ℕ) : ℤ :=
  ∑ k ∈ range n, f i k * f j k

def difference (s : Dyadic.Data) (n : ℕ) (L : Rows) (i j : ℕ) : ℤ :=
  80^2 * 2^168 * (intGram n (fun a => elem (L a)) i j -
    if i = j then 2^40 else 0) - 81^2 * intGram n (prod s n L) i j

theorem swap (s : Dyadic.Data) (n : ℕ) (L : Rows) (i j : ℕ) :
    difference s n L i j = difference s n L j i := by
  have h (f : ℕ → ℕ → ℤ) : intGram n f i j = intGram n f j i :=
    sum_congr rfl fun _ _ => mul_comm _ _
  rw [difference,difference,h,h (prod s n L)]
  simp only [eq_comm]

theorem Accepted.triangle (h : Accepted s n V) (hi : i < n) (hj : j ≤ i)
    (same : s.odd i = s.odd j) :
    (difference s n V.fwd i j).natAbs * (2*n) ≤ 80^2 * 2^208 := by
  have hj' : j < n := lt_of_le_of_lt hj hi
  have test := (h.facts hi).2
  rw [gramTest,every_eq] at test
  specialize test j (Nat.lt_succ_of_le hj)
  simp only [same,beq_self_eq_true,ite_true,target] at test
  replace test := of_decide_eq_true test
  rw [(h.input hi).packed.dot (h.input hj').packed h.positive h.size,
      (h.result hi).dot (h.result hj') h.positive h.size] at test
  exact test

theorem Accepted.gram (h : Accepted s n V) (hi : i < n) (hj : j < n)
    (same : s.odd i = s.odd j) :
    (difference s n V.fwd i j).natAbs * (2*n) ≤ 80^2 * 2^208 := by
  rcases le_total j i with h₀ | h₀
  · exact h.triangle hi h₀ same
  rw [swap]
  exact h.triangle hj h₀ same.symm

end Theory.KitaevCut.Inset.Machine.Guard
