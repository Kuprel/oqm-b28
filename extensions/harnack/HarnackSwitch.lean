import HarnackMinor

/-!
# A single bit affects only one subsequent flip rate
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Theory.KitaevCut.Harnack
open Matrix Join Set Splice Boundary Propagation
open scoped Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

variable {A B E F G : Mat n} {u v f : Cube n → ℝ}

def delta (F A : Mat n) : Mat n := F*A*F-A
def bump (t : ℝ) (n i : ℕ) : Mat n :=
  (4*(1+t)) • (1 : Mat n) + (4:ℝ) • edge n (i+1)

theorem delta_add (F A B : Mat n) : delta F (A+B) = delta F A + delta F B := by
  rw [delta,delta,delta,mul_add,add_mul];abel

theorem delta_scale (F A : Mat n) (r : ℝ) : delta F (r • A) = r • delta F A := by
  rw [delta,delta,mul_smul_comm,smul_mul_assoc,smul_sub]

theorem delta_zero (h : F*A = A*F) (hs : F*F = 1) : delta F A = 0 := by
  rw [delta,h,Matrix.mul_assoc,hs,mul_one,sub_self]

theorem delta_dup (F A : Mat n) : delta (dup F) (dup A) = dup (delta F A) := by
  rw [delta,delta,dup_sub,dup_mul,dup_mul]

def roof (A : Mat n) : Mat (n+1) := fromBlocks A 0 0 0

theorem delta_corner (A : Mat n) :
    delta (T (n+1)) (corner A) = roof A - corner A := by
  rw [delta,T,corner,roof]
  erw [fromBlocks_multiply,fromBlocks_multiply]
  simp

theorem corner_bound (ht : 0 < t) (n : ℕ) :
    Order (delta (T (n+1)) (corner (piece t n))) (bump t (n+1) 0) := by
  rw [delta_corner,bump,edge_step,← dup_one,← dup_scale,← dup_scale,← dup_add]
  rintro (i|i) (j|j)
  · change piece t n i j - 0 ≤ (4*(1+t))*(1 : Mat n) i j + 4*edge n 0 i j
    rw [piece,Matrix.sub_apply,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul]
    linarith only [next_le n i j,mul_nonneg (show 0 ≤ 4*(1+t) by positivity) (one_pos n i j)]
  · change (0:ℝ)-0 ≤ 0;norm_num
  · change (0:ℝ)-0 ≤ 0;norm_num
  · change 0 - piece t n i j ≤ (4*(1+t))*(1 : Mat n) i j + 4*edge n 0 i j
    rw [piece,Matrix.sub_apply,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul]
    linarith only [next_nonneg n i j,edge_nonneg n 0 i j]

theorem single_change (ht : 0 < t) (s : ℝ) (n i : ℕ) :
    Order (delta (bit n i) (generator t s n)) (bump t n i) := by
  induction n generalizing s i with
  | zero =>
    rw [bit,delta,one_mul,mul_one,sub_self]
    intro x y
    simp only [Matrix.zero_apply,bump,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    exact add_nonneg (mul_nonneg (by positivity) (one_pos 0 x y))
      (mul_nonneg (by norm_num) (edge_nonneg 0 (i+1) x y))
  | succ n ih =>
    rw [split ht,delta_add,delta_add,delta_scale,delta_zero (bit_pair _ _ _) (bit_sq _ _),
      smul_zero,add_zero]
    cases i with
    | zero =>
      rw [bit_first,delta_zero (dup_front _) (site_edge ht _).tsq,zero_add]
      exact corner_bound ht n
    | succ i =>
      rw [delta_zero (corner_comm _ _ _) (bit_sq _ _),add_zero,bit,delta_dup,
        bump,edge_step,← dup_one,← dup_scale,← dup_scale,← dup_add]
      exact dup_le (ih _ i)

end
end Theory.KitaevCut.Harnack
