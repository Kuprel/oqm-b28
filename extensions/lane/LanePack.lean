import LaneDigits

/-!
# Exact packing of integer vectors and both inverse identities
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Lane
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Splice ConeTest
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

def pack : (n : ℕ) → (Cube n → ℤ) → ℤ :=
  Nat.rec (motive:=fun n => (Cube n → ℤ) → ℤ) (fun f => f ())
    (fun n e f => e (fun i => f (.inl i)) + (size n:ℤ) * e (fun i => f (.inr i)))

theorem pack_succ (f : Cube (n+1) → ℤ) :
    pack (n+1) f = pack n (fun i => f (.inl i)) + (size n:ℤ) * pack n (fun i => f (.inr i)) :=
  rfl

theorem restore {r : ℕ} (hr : r < size n) :
    pack n (fun i => (digit n r i:ℤ)) = r := by
  induction n generalizing r with
  | zero =>
    change (digit 0 r ():ℤ) = _
    erw [digit_eq 0,show place 0 () = 0 from rfl,pow_zero,Nat.div_one,Nat.mod_eq_of_lt hr]
  | succ n ih =>
    rw [size_next] at hr
    have hl := ih (Nat.mod_lt r (size_pos n))
    have hh := ih (Nat.div_lt_of_lt_mul hr)
    rw [pack_succ]
    simp_rw [digit_left,digit_right,hl,hh]
    exact_mod_cast Nat.mod_add_div r (size n)

theorem encode (n : ℕ) (f : Cube n → ℤ)
    (hf : ∀ i, 0 ≤ f i ∧ f i < radix) :
    ∃ r : ℕ, r < size n ∧ pack n f = r ∧ ∀ i, (digit n r i:ℤ) = f i := by
  induction n with
  | zero =>
    refine ⟨(f ()).toNat,?_,(Int.toNat_of_nonneg (hf ()).1).symm,?_⟩
    · rw [size_zero];have := hf ();omega
    intro i
    cases i
    have hr : (f ()).toNat < radix := by have := hf ();omega
    erw [digit_eq 0,show place 0 () = 0 from rfl,pow_zero,Nat.div_one,Nat.mod_eq_of_lt hr,
      Int.toNat_of_nonneg (hf ()).1]
  | succ n ih =>
    obtain ⟨a,ha,hea,hfa⟩ := ih (fun i => f (.inl i)) (fun i => hf (.inl i))
    obtain ⟨b,hb,heb,hfb⟩ := ih (fun i => f (.inr i)) (fun i => hf (.inr i))
    refine ⟨a + size n * b,?_,?_,?_⟩
    · rw [size_next,← Nat.div_lt_iff_lt_mul (size_pos n),Nat.add_mul_div_left _ _ (size_pos n),
        Nat.div_eq_of_lt ha,zero_add]
      exact hb
    · rw [pack_succ,hea,heb,Nat.cast_add,Nat.cast_mul]
    intro i
    cases i with
    | inl i =>
      erw [digit_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]
      exact hfa i
    | inr i =>
      erw [digit_right,Nat.add_mul_div_left _ _ (size_pos n),Nat.div_eq_of_lt ha,zero_add]
      exact hfb i

theorem recover (f : Cube n → ℤ) (hf : ∀ i, 0 ≤ f i ∧ f i < radix) (i : Cube n) :
    (digit n (pack n f).toNat i:ℤ) = f i := by
  obtain ⟨r,_,hr,hh⟩ := encode n f hf
  rw [hr,Int.toNat_natCast,hh]

end
end Theory.KitaevCut.Lane
