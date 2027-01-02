import BulkWard
import CrossSizes

/-! The sum of many translates can have few nonzero anticommutators in each row. -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
namespace Theory.KitaevBlock.BulkEdge
open Matrix ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev KitaevBound KitaevLimit
open Qubit (σx σy σz)
open Bulk Surface Closure Interference _root_.Theory.KitaevBlock.Tilt Set Filter KitaevPauli
open scoped ComplexOrder Topology MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {n m d i : ℕ} {α t : ℝ}
def Sparse (A : Register (n+1)) (r : ℕ) : Prop :=
  Aᴴ = A ∧ A*A = 1 ∧ ∀ d i : ℕ, i ≤ d →
    ∃ U : Finset ℕ, U.card ≤ r ∧ ∀ j : ℕ, j ≤ d → j ∉ U →
      bracket (move σz A d i) (move σz A d j) = 0

theorem translated_star {A : Register (n+1)} (ha : Aᴴ = A) (d i : ℕ) :
    (move σz A d i)ᴴ = move σz A d i := by
  induction d generalizing i with
  | zero => exact ha
  | succ d ih => cases i <;> simp only [move,back_star,front_star,conjTranspose_one,sz_herm,ih]

theorem translated_sq {A : Register (n+1)} (ha : A*A = 1) (d i : ℕ) :
    move σz A d i * move σz A d i = 1 := by rw [move_mul,ha,move_one]

theorem bracket_le {A : Register (n+1)} (ha : Aᴴ = A) (hs : A*A = 1) (α : ℝ) (d i j : ℕ) :
    mean α (bracket (move σz A d i) (move σz A d j)) ≤ 2 := by
  let X := move σz A d i
  let Y := move σz A d j
  have p : (X-Y)ᴴ = X-Y := by rw [conjTranspose_sub,translated_star ha,translated_star ha]
  have q : (X-Y)*(X-Y) = 1+1-bracket X Y := by
    rw [sub_mul,mul_sub,mul_sub,show X*X = 1 from translated_sq hs d i,
      show Y*Y = 1 from translated_sq hs d j,bracket]
    abel
  have u := mean_mono α (square_nonneg p)
  rw [q,map_zero,map_sub,map_add,mean_one] at u
  change mean α (bracket X Y) ≤ 2
  linarith

theorem sparse_row {A : Register (n+1)} {r : ℕ} (h : Sparse A r) (α : ℝ) (d i : ℕ)
    (hi : i ≤ d) :
    (∑ j ∈ Finset.range (d+1),
      mean α (bracket (move σz A d i) (move σz A d j))) ≤ (r:ℝ)*2 := by
  obtain ⟨U,hU,k⟩ := h.2.2 d i hi
  let F := fun j => mean α (bracket (move σz A d i) (move σz A d j))
  calc
    _ = ∑ j ∈ Finset.range (d+1) ∩ U, F j := by
      symm
      apply Finset.sum_subset Finset.inter_subset_left
      intro j hj hj'
      have hh : j ∉ U := fun hs => hj' (Finset.mem_inter.mpr ⟨hj,hs⟩)
      exact (congrArg (mean α) (k j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hh)).trans
        (map_zero _)
    _ ≤ ∑ _j ∈ Finset.range (d+1) ∩ U, (2:ℝ) :=
      Finset.sum_le_sum fun _ _ => bracket_le h.1 h.2.1 _ _ _ _
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr ((Finset.card_le_card Finset.inter_subset_right).trans hU)) (by norm_num)

theorem sparse_bound {A : Register (n+1)} {r : ℕ} (h : Sparse A r) (α : ℝ) (d : ℕ) :
    mean α (total A d * total A d) ≤ ((d:ℝ)+1)*r := by
  have u := Finset.sum_le_sum (s := Finset.range (d+1)) fun i hi =>
    sparse_row h α d i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have k : total A d * total A d + total A d * total A d =
      ∑ i ∈ Finset.range (d+1), ∑ j ∈ Finset.range (d+1),
        bracket (move σz A d i) (move σz A d j) := by
    simp only [bracket, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, total]
  have t := congrArg (mean α) k
  simp only [map_sum,map_add] at t
  rw [← t,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_succ] at u
  linarith

end
end Theory.KitaevBlock.BulkEdge
