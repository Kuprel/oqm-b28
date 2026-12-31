import HarnackStep

/-!
# Local form of the one-pin square

The generator is a scalar shift of the negative squared charge.
In the one-bit tail there is no interaction beyond the right end.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Theory.KitaevCut.Harnack
open Matrix Join Set Splice Boundary Propagation
open scoped Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

variable {A B E F G : Mat n} {u v f : Cube n → ℝ}

def generator (t s : ℝ) (n : ℕ) : Mat n := s • (1 : Mat n) - arm t n * arm t n

def nextEdge : ∀ n, Mat n
  | 0 => 0
  | n+1 => J (n+1)

def piece (t : ℝ) (n : ℕ) : Mat n :=
  (4:ℝ) • nextEdge n - (4*(1+t)) • (1 : Mat n)

def corner (A : Mat n) : Mat (n+1) := fromBlocks 0 0 0 A

theorem site_edge (ht : 0 < t) (n : ℕ) : Site t (arm t n) (T n) (nextEdge n) := by
  cases n with
  | succ n => exact endpoint ht n
  | zero =>
    obtain ⟨Y,h⟩ := has_site ht 0
    have a := h.anti
    rw [arm_zero,T,smul_mul_assoc,one_mul,one_mul] at a
    have e : Y = 0 := by
      have k : (2:ℝ) • Y = 0 := by
        calc
          _ = t • (1 : Mat 0) + t • (1 : Mat 0) -
              (2:ℝ) • (t • (1 : Mat 0) - Y) := by module
          _ = _ := sub_eq_zero.mpr a
      exact (smul_eq_zero.mp k).resolve_left (by norm_num)
    rw [e] at h
    exact h

theorem split (ht : 0 < t) (s : ℝ) (n : ℕ) :
    generator t s (n+1) = dup (generator t (s-t^2) n) +
      (2*t) • edge (n+1) 0 + corner (piece t n) := by
  rw [generator,arm_succ]
  erw [P_sq (site_edge ht n) 1]
  rw [generator,edge_first,J,corner,piece,
    one_mul,← dup_one,← dup_scale,dup,dup]
  apply sub_eq_iff_eq_add.mpr
  erw [fromBlocks_smul,fromBlocks_add,fromBlocks_add,fromBlocks_add]
  congr 1 <;> module

theorem bit_last (hi : n ≤ i) : bit n i = 1 := by
  induction n generalizing i with
  | zero => rw [bit]
  | succ n ih =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    rw [bit,ih (by omega),dup_one]

theorem edge_last (hi : n ≤ i) : edge n i = 1 := by
  rw [edge,bit_last hi,bit_last (by omega : n ≤ i+1),one_mul]

theorem bit_pair (n i j : ℕ) : bit n i * edge n j = edge n j * bit n i := by
  rw [edge,← Matrix.mul_assoc,bits_comm,Matrix.mul_assoc,bits_comm n i (j+1),Matrix.mul_assoc]

theorem edge_sq (n i : ℕ) : edge n i * edge n i = 1 := by
  rw [edge,← Matrix.mul_assoc,Matrix.mul_assoc (bit n i),bits_comm n (i+1) i,
    ← Matrix.mul_assoc,bit_sq,one_mul,bit_sq]

theorem next_nonneg (n : ℕ) : Entries (nextEdge n) := by
  cases n with
  | zero => exact Entries.zero _
  | succ n => rw [nextEdge,← edge_first];exact edge_nonneg _ _

theorem next_le (n : ℕ) : Order (nextEdge n) (edge n 0) := by
  cases n with
  | zero => exact edge_nonneg _ _
  | succ n => rw [nextEdge,edge_first];intro i j;exact le_rfl

theorem bit_next (n i : ℕ) : bit n i * nextEdge n = nextEdge n * bit n i := by
  cases n with
  | zero => rw [nextEdge,mul_zero,zero_mul]
  | succ n => rw [nextEdge,← edge_first,bit_pair]

theorem bit_piece (t : ℝ) (n i : ℕ) : bit n i * piece t n = piece t n * bit n i := by
  rw [piece,mul_sub,sub_mul,mul_smul_comm,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,
    bit_next,mul_one,one_mul]

theorem corner_comm (t : ℝ) (n i : ℕ) :
    bit (n+1) (i+1) * corner (piece t n) = corner (piece t n) * bit (n+1) (i+1) := by
  rw [bit,dup,corner]
  erw [fromBlocks_multiply,fromBlocks_multiply]
  simp only [zero_mul,mul_zero,zero_add,bit_piece]
  rfl

end
end Theory.KitaevCut.Harnack
