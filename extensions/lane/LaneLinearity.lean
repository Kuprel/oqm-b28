import LanePack

/-!
# Distributing a charge row across every digit of the input
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Lane
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Splice ConeTest
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

theorem pack_add (f g : Cube n → ℤ) :
    pack n (fun i => f i + g i) = pack n f + pack n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pack_succ,pack_succ f,pack_succ g,ih (fun i => f (.inl i)) (fun i => g (.inl i)),
      ih (fun i => f (.inr i)) (fun i => g (.inr i))]
    ring

theorem pack_sub (f g : Cube n → ℤ) :
    pack n (fun i => f i - g i) = pack n f - pack n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pack_succ,pack_succ f,pack_succ g,ih (fun i => f (.inl i)) (fun i => g (.inl i)),
      ih (fun i => f (.inr i)) (fun i => g (.inr i))]
    ring

theorem pack_mul (a : ℤ) (f : Cube n → ℤ) :
    pack n (fun i => a * f i) = a * pack n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pack_succ,pack_succ f,ih (fun i => f (.inl i)),ih (fun i => f (.inr i))]
    ring

theorem packed_product (a d : ℤ) (n : ℕ) (x : Cube n → Cube m → ℤ) (i : Cube n) :
    applyInt a d n (fun p => pack m (x p)) i =
      pack m (fun q => applyInt a d n (fun p => x p q) i) := by
  induction n with
  | zero =>
    erw [applyInt]
    exact (pack_mul a (x i)).symm
  | succ n ih =>
    cases i with
    | inl i =>
      erw [applyInt,ih (fun j => x (.inl j)),← pack_mul,← pack_add]
      rfl
    | inr i =>
      erw [applyInt,ih (fun j => x (.inr j)),← pack_mul,← pack_sub,← pack_mul,← pack_sub]
      rfl

end
end Theory.KitaevCut.Lane
