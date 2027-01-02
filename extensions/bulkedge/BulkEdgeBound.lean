import BulkEdgeBits

/-! A size-independent bound for the local anticommutator joining the two ends. -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
namespace Theory.KitaevBlock.BulkEdge
open Matrix ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev KitaevBound KitaevLimit
open Qubit (σx σy σz)
open Bulk Surface Closure Interference _root_.Theory.KitaevBlock.Tilt Set Filter KitaevPauli
open scoped ComplexOrder Topology MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {n m d i : ℕ} {α t : ℝ}
theorem together {A B : Register (n+1)} (hA : Aᴴ = A) (hB : Bᴴ = B) (α : ℝ) :
    mean α ((A+B)*(A+B)) ≤ 2*(mean α (A*A)+mean α (B*B)) := by
  have v := mean_mono α (square_nonneg
    (show (A-B)ᴴ = A-B by rw [conjTranspose_sub,hA,hB]))
  simp only [sub_mul,mul_sub,map_sub,map_zero] at v
  simp only [add_mul,mul_add,map_add]
  linarith

theorem total_add (A B : Register (n+1)) (d : ℕ) :
    total (A+B) d = total A d + total B d := by
  simp only [total,move_add,Finset.sum_add_distrib]

theorem total_star {A : Register (n+1)} (hA : Aᴴ = A) (d : ℕ) :
    (total A d)ᴴ = total A d := by
  rw [total,conjTranspose_sum]
  exact Finset.sum_congr rfl fun _ _ => translated_star hA _ _

theorem four_sparse {A B C D : Register (n+1)}
    (hA : Sparse A 1) (hB : Sparse B 1) (hC : Sparse C 3) (hD : Sparse D 3) (α : ℝ) (d : ℕ) :
    mean α (total (A+B+(C+D)) d * total (A+B+(C+D)) d) ≤ ((d:ℝ)+1)*32 := by
  have p := together (total_star hA.1 d) (total_star hB.1 d) α
  have q := together (total_star hC.1 d) (total_star hD.1 d) α
  have r := together
    (total_star (show (A+B)ᴴ = A+B by rw [conjTranspose_add,hA.1,hB.1]) d)
    (total_star (show (C+D)ᴴ = C+D by rw [conjTranspose_add,hC.1,hD.1]) d) α
  simp only [total_add] at r ⊢
  have a := sparse_bound hA α d
  have b' := sparse_bound hB α d
  have c' := sparse_bound hC α d
  have f := sparse_bound hD α d
  norm_num at a b' c' f
  linarith only [a,b',c',f,p,q,r]

theorem test_bound (α : ℝ) (n d : ℕ) :
    mean α (total (pad (test n)) d * total (pad (test n)) d) ≤ ((d:ℝ)+1)*32 := by
  have p : pad (test n) = pad (head (n+2)) + pad (tailX n) +
      (pad (pairL (n+1)*tailX n) + pad (zR n*head (n+2))) := by
    simp only [test,witness,add_mul,one_mul,pad,back_add,front_add]
    abel
  rw [p]
  refine four_sparse ?_ ?_ (sparse_left n) (sparse_right n) _ _
  · rw [head_beta,pad_single]
    exact single_site _
  · rw [tailX,pad_single]
    exact single_site _

theorem ends_bound (ha : α ∈ Icc (0:ℝ) (1/2)) (n : ℕ) :
    mean α (bracket (block (n+4) α) (pad (test n)))^2 ≤ 256*densityE α := by
  have p := ward (test_ok n) ha (b := 0) (c := 32) (by norm_num) fun d => by
    rw [add_zero]
    exact test_bound α n d
  linarith only [p]

theorem control_bound (ha : α ∈ Icc (0:ℝ) (1/2)) (n : ℕ) :
    mean α (control (n+1) α) ≤ 32*α*Real.sqrt (densityE α) := by
  have u := mean_mono α (cross_control n α)
  rw [map_zero,map_sub,map_smul,smul_eq_mul,mean_inside] at u
  have v := ends_bound ha (n+1)
  have r := Real.sqrt_nonneg (densityE α)
  have h : mean α (bracket (block (n+5) α) (pad (test (n+1)))) ≤
      16*Real.sqrt (densityE α) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (density_nonneg ha)]
    linarith only [v]
  linarith only [u,mul_le_mul_of_nonneg_left h ha.1]

end
end Theory.KitaevBlock.BulkEdge
