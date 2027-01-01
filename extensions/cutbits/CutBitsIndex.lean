import CutBarrierScale
import PackedCutDigit

/-!
# Coordinates and bit operations for the signed cut
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Theory.KitaevCut.CutBits
open Matrix Finset Set KitaevLimit Theory.KitaevCut.Localization PackedCut Barrier
noncomputable section
variable {n j k i s r m l : ℕ} {a b p h L M e t d : ℤ} {X Y Z : ℕ}

noncomputable def index : ∀ n, Cube n → ℕ
  | 0, _ => 0
  | n+1, x => Sum.elim (fun u => 2*index n u) (fun u => 2*index n u+1) x

theorem index_zero (n : ℕ) : index n (vac n) = 0 := by
  induction n <;> simp [index,vac, *]

theorem index_lt (x : Cube n) : index n x < 2^n := by
  induction n with
  | zero => simp [index]
  | succ n ih =>
    cases x with
    | inl x | inr x =>
      simp only [index,Sum.elim_inl,Sum.elim_inr,pow_succ]
      have := ih x
      omega

theorem index_injective (n : ℕ) : Function.Injective (index n) := by
  induction n with
  | zero => exact fun x y _ => Subsingleton.elim (α := Unit) x y
  | succ n ih =>
    intro x y h
    cases x <;> cases y <;> simp only [index,Sum.elim_inl,Sum.elim_inr] at h
    · exact congrArg Sum.inl (ih (by omega))
    · omega
    · omega
    · exact congrArg Sum.inr (ih (by omega))

theorem index_onto (hi : i < 2^n) : ∃ x : Cube n, index n x = i := by
  induction n generalizing i with
  | zero =>
    exact ⟨(),show 0 = i by simpa using (Nat.lt_one_iff.mp (show i < 1 by simpa using hi)).symm⟩
  | succ n ih =>
    rw [pow_succ] at hi
    obtain ⟨y,hy⟩ := ih (i := i/2) (by omega)
    by_cases h : i%2 = 0
    · exact ⟨Sum.inl y,show 2 * index n y = i by omega⟩
    · exact ⟨Sum.inr y,show 2 * index n y + 1 = i by omega⟩

noncomputable def bit : ∀ n, ℕ → Cube n → Bool
  | 0, _, _ => false
  | _+1, 0, x => Sum.elim (fun _ => false) (fun _ => true) x
  | n+1, j+1, x => Sum.elim (bit n j) (bit n j) x

noncomputable def flip : ∀ n, ℕ → Cube n → Cube n
  | 0, _, _ => ()
  | _+1, 0, x => Sum.elim Sum.inr Sum.inl x
  | n+1, j+1, x => Sum.elim (Sum.inl ∘ flip n j) (Sum.inr ∘ flip n j) x

theorem ixL (x : Cube n) : index (n+1) (Sum.inl x) = 2*index n x := rfl
theorem ixR (x : Cube n) : index (n+1) (Sum.inr x) = 2*index n x+1 := rfl
theorem flipL (x : Cube n) (j : ℕ) :
    flip (n+1) (j+1) (Sum.inl x) = Sum.inl (flip n j x) := rfl
theorem flipR (x : Cube n) (j : ℕ) :
    flip (n+1) (j+1) (Sum.inr x) = Sum.inr (flip n j x) := rfl

theorem flip_last (x : Cube n) : flip n n x = x := by
  induction n with
  | zero => cases x; rfl
  | succ n ih => cases x <;> simp only [flipL,flipR,ih] <;> rfl

theorem flip_lower (x : Cube n) (hj : j < n) (hb : bit n j x = false) :
    index n (flip n j x) = index n x + 2^j := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => cases x with
      | inl x => rfl
      | inr x => exact nomatch (show true = false from hb)
    | succ j =>
      cases x with
      | inl x | inr x =>
        have h := ih x (Nat.lt_of_succ_lt_succ hj) hb
        simp only [flipL,flipR,ixL,ixR,h,pow_succ]
        ring

theorem flip_upper (x : Cube n) (hj : j < n) (hb : bit n j x = true) :
    index n x = index n (flip n j x) + 2^j := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => cases x with
      | inl x => exact nomatch (show false = true from hb)
      | inr x => rfl
    | succ j =>
      cases x with
      | inl x | inr x =>
        have h := ih x (Nat.lt_of_succ_lt_succ hj) hb
        simp only [flipL,flipR,ixL,ixR,h,pow_succ]
        ring

end
end Theory.KitaevCut.CutBits
