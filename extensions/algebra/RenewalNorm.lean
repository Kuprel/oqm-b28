import RenewalIdentity

/-!
# Euclidean norms on words of fixed length

A split at a fixed position has the norm of a tensor product. The bound
for a product of series follows by summing over these positions.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal
open Finset
noncomputable section

def word : (n : ℕ) → Cube n → Word
  | 0, _ => []
  | n+1, .inl v => false :: word n v
  | n+1, .inr v => true :: word n v

@[simp] theorem word_length (n : ℕ) (v : Cube n) : (word n v).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases v <;> simp [word, ih]

def layer (n : ℕ) (f : Series) : Cube n → ℝ := fun v => f (word n v)
def mass (n : ℕ) (f : Series) : ℝ := ∑ v : Cube n, layer n f v ^ 2
def size (n : ℕ) (f : Series) : ℝ := Real.sqrt (mass n f)

variable (n : ℕ) (f g : Series)

theorem mass_nonneg : 0 ≤ mass n f := sum_nonneg fun _ _ => sq_nonneg _
theorem size_nonneg : 0 ≤ size n f := Real.sqrt_nonneg _
theorem size_sq : size n f ^ 2 = mass n f := Real.sq_sqrt (mass_nonneg n f)
theorem mass_dot : mass n f = layer n f ⬝ᵥ layer n f := by simp [mass, dotProduct, pow_two]

theorem mass_zero : mass 0 f = f [] ^ 2 := by
  change (∑ _ : Unit, f [] ^ 2) = _
  simp

theorem mass_succ : mass (n+1) f = mass n (tailAt false f) + mass n (tailAt true f) := by
  change (∑ v : Cube n ⊕ Cube n, layer (n+1) f v ^ 2) = _
  rw [Fintype.sum_sum_type]
  rfl

@[simp] theorem size_zero : size 0 f = |f []| := by rw [size, mass_zero, Real.sqrt_sq_eq_abs]

theorem size_add : size n (f + g) ≤ size n f + size n g := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt univ (layer n f) (layer n g)
  have hcross : ∑ v : Cube n, layer n f v * layer n g v ≤ size n f * size n g := by
    simpa [size, mass, pow_two] using h
  have he : mass n (f+g) = mass n f + 2 * (∑ v : Cube n, layer n f v * layer n g v)
      + mass n g := by
    simp only [mass, layer, Pi.add_apply, add_sq, sum_add_distrib, Finset.mul_sum, mul_assoc]
  have hf := size_nonneg n f
  have hg := size_nonneg n g
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg hf hg, ?_⟩
  rw [he, ← size_sq, ← size_sq]
  nlinarith

@[simp] theorem size_neg : size n (-f) = size n f := by simp [size, mass, layer]
theorem size_sub : size n (f - g) ≤ size n f + size n g := by
  simpa [sub_eq_add_neg] using size_add n f (-g)

theorem size_sum {ι : Type} (s : Finset ι) (F : ι → Series) :
    size n (∑ i ∈ s, F i) ≤ ∑ i ∈ s, size n (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [size, mass, layer]
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (size_add ..).trans (add_le_add le_rfl ih)

def part : ℕ → Series → Series → Series
  | 0, f, g => f [] • g
  | k+1, f, g => fun w => match w with
      | [] => 0
      | i :: u => part k (tailAt i f) g u

theorem part_sum (w : Word) : (f ⋆ᵣ g) w =
    ∑ k ∈ range (w.length+1), part k f g w := by
  induction w generalizing f with
  | nil => simp [part]
  | cons i w ih =>
    rw [mul, List.length_cons, sum_range_succ', ih]
    simp [part, add_comm]

theorem mass_part {k : ℕ} (hk : k ≤ n) :
    mass n (part k f g) = mass k f * mass (n-k) g := by
  induction k generalizing f n with
  | zero =>
    rw [mass_zero, Nat.sub_zero]
    simp only [mass, part, layer, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [mass_succ, mass_succ k, Nat.succ_sub_succ_eq_sub, _root_.add_mul]
      have ht (i : Bool) : tailAt i (part (k+1) f g) = part k (tailAt i f) g := rfl
      rw [ht, ht, ih _ _ (by omega), ih _ _ (by omega)]

theorem size_part {k : ℕ} (hk : k ≤ n) :
    size n (part k f g) = size k f * size (n-k) g := by
  rw [size, mass_part n f g hk, Real.sqrt_mul (mass_nonneg k f)]
  rfl

theorem size_mul : size n (f ⋆ᵣ g) ≤
    ∑ k ∈ range (n+1), size k f * size (n-k) g := by
  have e : layer n (f ⋆ᵣ g) = layer n (∑ k ∈ range (n+1), part k f g) := by
    funext v
    simp only [layer, part_sum, word_length, Finset.sum_apply]
  have h : size n (f ⋆ᵣ g) = size n (∑ k ∈ range (n+1), part k f g) := by
    simp only [size, mass, e]
  rw [h]
  refine (size_sum ..).trans (le_of_eq (sum_congr rfl ?_))
  intro k hk
  exact size_part n f g (Nat.lt_succ_iff.mp (mem_range.mp hk))

theorem trial_mono : Monotone (fun n => size n (trial f)) := by
  apply monotone_nat_of_le_succ
  intro k
  apply Real.sqrt_le_sqrt
  rw [mass_succ, trial0]
  exact le_add_of_nonneg_right (mass_nonneg ..)

theorem trial_pos : 0 < size n (trial f) := by
  have h := trial_mono f (Nat.zero_le n)
  have h0 : 0 < size 0 (trial f) := by simp
  exact h0.trans_le h

end
end Theory.KitaevCut.Renewal
