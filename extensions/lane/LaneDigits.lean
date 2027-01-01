import ConeTestRun

/-!
# Storing a row as a natural number with 64 bits per entry
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Lane
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Splice ConeTest
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

def radix : ℕ := 2^64
def width (n : ℕ) := 64 * 2^n
def size (n : ℕ) := 2^(width n)

theorem size_zero : size 0 = radix := rfl

theorem width_next (n : ℕ) : width (n+1) = width n + width n := by
  rw [width,width,pow_succ]; ring

theorem size_next (n : ℕ) : size (n+1) = size n * size n := by
  rw [size,width_next,pow_add]; rfl

theorem size_pos (n : ℕ) : 0 < size n := by unfold size; positivity

def place : (n : ℕ) → Cube n → ℕ :=
  Nat.rec (motive:=fun n => Cube n → ℕ) (fun _ => 0)
    (fun n f => Sum.elim f (fun i => width n + f i))

theorem place_bound (n : ℕ) (i : Cube n) : place n i + 64 ≤ width n := by
  induction n with
  | zero => exact le_refl _
  | succ n ih =>
    rw [width_next]
    cases i with
    | inl i => exact (ih i).trans (Nat.le_add_right _ _)
    | inr i =>
      change width n + place n i + 64 ≤ _
      rw [add_assoc]
      exact Nat.add_le_add_left (ih i) _

def digit (n r : ℕ) (i : Cube n) : ℕ := (r >>> place n i) &&& (2^64-1)

theorem digit_eq (n r : ℕ) (i : Cube n) :
    digit n r i = r / 2^place n i % radix := by
  rw [digit,Nat.shiftRight_eq_div_pow,Nat.and_two_pow_sub_one_eq_mod,radix]

theorem digit_left (n r : ℕ) (i : Cube n) :
    digit (n+1) r (Sum.inl i) = digit n (r % size n) i := by
  erw [digit_eq (n+1),digit_eq]
  change r / 2^place n i % radix = _
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (place_bound n i)
  have he : size n = 2^place n i * (radix * 2^m) := by
    rw [size,hm,add_assoc,pow_add,pow_add _ 64,radix]
  rw [he,Nat.mod_mul_right_div_self,Nat.mod_mul_right_mod]

theorem digit_right (n r : ℕ) (i : Cube n) :
    digit (n+1) r (Sum.inr i) = digit n (r / size n) i := by
  erw [digit_eq (n+1),digit_eq,size,Nat.div_div_eq_div_mul,← pow_add]
  rfl

end
end Theory.KitaevCut.Lane
