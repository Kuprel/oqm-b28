import PropagationEnergy

/-!
# Support of the charge on the first block

In the original coordinates this operator can only flip a single
bit in the block. We use a separate weight for its first bit.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Propagation
open Filter Matrix Join Set KitaevLimit _root_.Theory.KitaevCut.Localization Splice Descent Boundary
open scoped Topology Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

theorem front_start (t : ℝ) (n : ℕ) : front t n 0 = t • T (n+1) := by
  change front t n 0 = t • T (n+1+0)
  rw [front,arm_zero,t_join 0 n]
  ext a b
  obtain ⟨⟨x,i,y⟩,rfl⟩ := (pack n 0).surjective a
  obtain ⟨⟨x',j,y'⟩,rfl⟩ := (pack n 0).surjective b
  simp only [box_at,Matrix.smul_apply,smul_eq_mul,T,mul_assoc]

theorem front_step (t : ℝ) (n m : ℕ) :
    front t n (m+1) = P t 1 (front t n m) (T (n+1+m)) := by
  rw [front,front,arm_succ,t_join m n]
  ext a b
  obtain ⟨⟨x,i,y⟩,rfl⟩ := (pack n (m+1)).surjective a
  obtain ⟨⟨x',j,y'⟩,rfl⟩ := (pack n (m+1)).surjective b
  erw [box_at (m := m+1) (n := n)]
  rcases x with x|x <;> rcases x' with x'|x' <;>
    simp only [pack_inl,pack_inr,P,fromBlocks_apply₁₁,fromBlocks_apply₁₂,
      fromBlocks_apply₂₁,fromBlocks_apply₂₂,Matrix.neg_apply,Matrix.sub_apply,
      Matrix.smul_apply,smul_eq_mul,one_mul,box_at] <;>
    cases i <;> cases j <;>
    simp [X,Matrix.one_apply,(pack n m).injective.eq_iff] <;>
    split_ifs <;> first | ring1 | grind

def row (t : ℝ) (n m : ℕ) : Mat (n+1+m) :=
  t • T (n+1+m) +
    (t+2) • (∑ i ∈ Finset.range m, bit (n+1+m) (i+1))

theorem row_start (t : ℝ) (n : ℕ) : row t n 0 = t • T (n+1) := by
  simp [row]

theorem bit_sum (n m : ℕ) :
    dup (∑ i ∈ Finset.range m, bit n i) =
      ∑ i ∈ Finset.range m, bit (n+1) (i+1) := by
  induction m with
  | zero => simp [dup_zero]
  | succ m ih => rw [Finset.sum_range_succ,Finset.sum_range_succ,dup_add,ih]; rfl

theorem row_step (t : ℝ) (n m : ℕ) :
    row t n (m+1) =
      t • T (n+1+m+1) + dup (row t n m + (2:ℝ) • T (n+1+m)) := by
  erw [row,row,← bit_sum (n+1+m) (m+1),Finset.sum_range_succ',bit_first,← dup_scale]
  congr 2; module

theorem P_abs {A B : Mat n} (ht : 0 < t) (h : ∀ x y, |A x y| ≤ B x y)
    (x y : Cube (n+1)) :
    |P t 1 A (T n) x y| ≤ (t • T (n+1) + dup (B + (2:ℝ) • T n)) x y := by
  have aux (i j : Cube n) : 0 ≤ T n i j := (site ht n).tpos i j
  rcases x with i|i <;> rcases y with j|j
  · change |A i j| ≤ t * 0 + (B i j + 2 * T n i j)
    rw [mul_zero,zero_add]
    exact (h i j).trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) (aux i j)))
  · change |1*t * (1 : Mat n) i j| ≤ t * (1 : Mat n) i j + 0
    rw [one_mul,add_zero,abs_of_nonneg (mul_nonneg ht.le (one_pos _ i j))]
  · change |1*t * (1 : Mat n) i j| ≤ t * (1 : Mat n) i j + 0
    rw [one_mul,add_zero,abs_of_nonneg (mul_nonneg ht.le (one_pos _ i j))]
  · change |-A i j - 2*T n i j| ≤ t * 0 + (B i j + 2*T n i j)
    rw [mul_zero,zero_add]
    apply (abs_sub _ _).trans
    rw [abs_neg,abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (aux i j))]
    exact add_le_add_left (h i j) _

theorem front_abs (ht : 0 < t) (n m : ℕ) :
    ∀ x y, |front t n m x y| ≤ row t n m x y := by
  induction m with
  | zero =>
    rw [front_start,row_start]
    exact fun x y => (abs_of_nonneg (mul_nonneg ht.le ((site ht _).tpos x y))).le
  | succ m ih =>
    rw [front_step,row_step]
    exact P_abs ht ih

theorem front_le (ht : 0 < t) {u : Cube (n+1+m) → ℝ} (hu : 0 ≤ u) :
    u ⬝ᵥ (front t n m *ᵥ u) ≤ u ⬝ᵥ (row t n m *ᵥ u) :=
  dotProduct_le_dotProduct_of_nonneg_left
    (fun x => dotProduct_le_dotProduct_of_nonneg_right
      (fun y => (le_abs_self _).trans (front_abs ht n m x y)) hu) hu

end
end Theory.KitaevCut.Propagation
