import InsetGuardDot

/-!
# A packed row is determined by its signed expansion
-/

set_option autoImplicit false
set_option exponentiation.threshold 512
namespace Theory.KitaevCut.Inset.Machine.Guard
open Finset

theorem signed_expansion {x n : ℕ} (hx : x < radix^n) :
    (x : ℤ) - center n = ∑ i ∈ range n, (radix:ℤ)^i * elem x i := by
  have h : x = ∑ i ∈ range n, radix^i * digit x i := by
    simp only [digit_eq]
    rw [← unpack]
    exact (Nat.mod_eq_of_lt hx).symm
  unfold center
  rw [← Nat.geomSum_eq (show 2 ≤ radix by decide) n]
  have hplace := congrArg (fun t : ℕ => (t:ℤ)) h
  push_cast at hplace ⊢
  rw [hplace,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold elem
  ring

theorem read_nat {f : ℕ → ℕ} {n : ℕ} (hf : ∀ i < n, f i < radix) :
    ∀ k < n, (∑ i ∈ range n, radix^i * f i) / radix^k % radix = f k := by
  induction n generalizing f with
  | zero => intro _ h; omega
  | succ n ih =>
    have hd : (∑ i ∈ range (n+1), radix^i * f i) / radix =
          (∑ i ∈ range n, radix^i * f (i+1)) ∧
        (∑ i ∈ range (n+1), radix^i * f i) % radix = f 0 := by
      apply (Nat.div_mod_unique (show 0 < radix by decide)).mpr
      refine ⟨?_,hf 0 (by omega)⟩
      rw [Finset.sum_range_succ',Finset.mul_sum]
      simp only [pow_zero,one_mul,pow_succ',mul_assoc]
      exact Nat.add_comm _ _
    intro k h
    cases k with
    | zero => simpa only [pow_zero,Nat.div_one] using hd.2
    | succ k =>
      rw [pow_succ',← Nat.div_div_eq_div_mul,hd.1]
      exact ih (f := fun j => f (j+1)) (fun i hi => hf _ (by omega)) k (by omega)

theorem read_signed {f : ℕ → ℤ} {n x : ℕ}
    (h : (x:ℤ) - center n = ∑ i ∈ range n, (radix:ℤ)^i * f i)
    (hb : ∀ i < n, |f i| < (bias:ℤ)) (k : ℕ) (hk : k < n) :
    elem x k = f k ∧ digit x k < 2*bias := by
  let g : ℕ → ℕ := fun i => (f i + (bias:ℤ)).toNat
  have h₀ (i : ℕ) (hi : i < n) : (g i:ℤ) = f i + (bias:ℤ) := by
    have := abs_lt.mp (hb i hi)
    exact Int.toNat_of_nonneg (by linarith)
  have h₁ (i : ℕ) (hi : i < n) : g i < 2*bias := by
    have hz := (abs_lt.mp (hb i hi)).2
    zify
    rw [h₀ i hi]
    linarith
  have hx : x = ∑ i ∈ range n, radix^i * g i := by
    zify
    rw [sub_eq_iff_eq_add.mp h,center,← Nat.geomSum_eq (show 2 ≤ radix by decide) n]
    push_cast
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [h₀ i (mem_range.mp hi)]
    ring
  have hd : digit x k = g k := by
    rw [digit_eq,hx]
    exact read_nat (fun i hi => (h₁ i hi).trans (show 2*bias < radix by decide)) k hk
  rw [elem,hd,h₀ k hk,add_sub_cancel_right]
  exact ⟨rfl,h₁ _ hk⟩

end Theory.KitaevCut.Inset.Machine.Guard
