import PropagationContact

/-!
# Single and adjacent flips at an arbitrary distance from the boundary
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Propagation
open Filter Matrix Join Set KitaevLimit _root_.Theory.KitaevCut.Localization Splice Descent Boundary
open scoped Topology Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

def dup (A : Mat n) : Mat (n+1) := fromBlocks A 0 0 A

variable {A B : Mat n}

theorem dup_tr (A : Mat n) : (dup A)ᵀ = dup Aᵀ := by
  ext (i|i) (j|j) <;> rfl

theorem dup_one (n : ℕ) : dup (1 : Mat n) = 1 := fromBlocks_one

theorem dup_zero (n : ℕ) : dup (0 : Mat n) = 0 := by
  ext (a|a) (b|b) <;> rfl

theorem dup_mul (A B : Mat n) : dup (A * B) = dup A * dup B := by
  rw [dup,dup,dup]
  erw [fromBlocks_multiply]
  simp
  rfl

theorem dup_add (A B : Mat n) : dup (A+B) = dup A + dup B := by
  rw [dup,dup,dup]
  erw [fromBlocks_add]
  simp
  rfl

theorem dup_scale (a : ℝ) (A : Mat n) : dup (a • A) = a • dup A := by
  rw [dup,dup]
  erw [fromBlocks_smul]
  simp
  rfl

theorem dup_sub (A B : Mat n) : dup (A-B) = dup A - dup B := by
  rw [sub_eq_add_neg,← neg_one_smul ℝ B,dup_add,dup_scale,neg_one_smul,sub_eq_add_neg]

theorem dup_le (hab : ∀ i j, A i j ≤ B i j) : ∀ i j, dup A i j ≤ dup B i j := by
  rintro (i|i) (j|j)
  · exact hab i j
  · exact le_rfl
  · exact le_rfl
  · exact hab i j

theorem dup_front (A : Mat n) : T (n+1) * dup A = dup A * T (n+1) := by
  rw [T,dup]
  erw [fromBlocks_multiply,fromBlocks_multiply]
  simp
  rfl

noncomputable def bit : (n : ℕ) → ℕ → Mat n
  | 0,_ => 1
  | n+1,0 => T (n+1)
  | n+1,i+1 => dup (bit n i)

def edge (n i : ℕ) : Mat n := bit n i * bit n (i+1)

theorem bit_first (n : ℕ) : bit n 0 = T n := by cases n <;> rfl

theorem edge_first (n : ℕ) : edge (n+1) 0 = J (n+1) := by
  rw [edge,bit_first,bit,bit_first,dup,J,T]
  erw [fromBlocks_multiply]
  simp
  rfl

theorem edge_step (n i : ℕ) : edge (n+1) (i+1) = dup (edge n i) := by
  rw [edge,edge,bit,bit,dup_mul]

theorem bit_tr (n i : ℕ) : (bit n i)ᵀ = bit n i := by
  induction n generalizing i with
  | zero => simp [bit]
  | succ n ih =>
    cases i with
    | zero => rw [bit_first];exact (site zero_lt_one (n+1)).tsym
    | succ i => rw [bit,dup_tr,ih]

theorem bit_sq (n i : ℕ) : bit n i * bit n i = 1 := by
  induction n generalizing i with
  | zero => simp [bit]
  | succ n ih =>
    cases i with
    | zero => rw [bit_first];exact (site zero_lt_one (n+1)).tsq
    | succ i => rw [bit,← dup_mul,ih,dup_one]

theorem bit_nonneg (n i : ℕ) : ∀ x y, 0 ≤ bit n i x y := by
  induction n generalizing i with
  | zero => intro a b; simp [bit,Matrix.one_apply]; split <;> norm_num
  | succ n ih =>
    cases i with
    | zero => rw [bit_first];exact (site zero_lt_one (n+1)).tpos
    | succ i =>
      rw [bit]
      have h := dup_le (A := (0 : Mat n)) (B := bit n i) (ih i)
      rwa [dup_zero] at h

theorem bits_comm (n i j : ℕ) : bit n i * bit n j = bit n j * bit n i := by
  induction n generalizing i j with
  | zero => simp [bit]
  | succ n ih =>
    cases i <;> cases j
    · rfl
    · exact dup_front _
    · exact (dup_front _).symm
    · rw [bit,bit,← dup_mul,← dup_mul,ih]

theorem bit_edge (n i : ℕ) : bit n i * edge n i = bit n (i+1) := by
  rw [edge,← Matrix.mul_assoc,bit_sq,one_mul]

theorem bit_pos {v : Cube n → ℝ} (h : 0 ≤ v) (i : ℕ) : 0 ≤ bit n i *ᵥ v :=
  fun x => dotProduct_nonneg_of_nonneg (bit_nonneg n i x) h

theorem edge_nonneg (n i : ℕ) : ∀ x y, 0 ≤ edge n i x y :=
  fun x y => Finset.sum_nonneg fun j _ => mul_nonneg (bit_nonneg n i x j)
    (bit_nonneg n (i+1) j y)

end
end Theory.KitaevCut.Propagation
