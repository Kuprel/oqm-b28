import HitPiece

/-!
# Cutting the excursion at an intermediate time
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Hit
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y α β d : ℝ}

def Kmat (α : ℝ) (n : ℕ) : Table n :=
  (Survival.factor (parameter α) n)⁻¹ • kernel (parameter α) n

theorem K_step (α : ℝ) (v : Vec n) : Kmat α n *ᵥ v = step α v := by rw [Kmat,smul_mulVec,step]

theorem K_symm (α : ℝ) (n : ℕ) : (Kmat α n)ᵀ = Kmat α n := by
  rw [Kmat,transpose_smul,kernel_symm]

theorem K_nn (ha : α ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) (i j : Config n) : 0 ≤ Kmat α n i j :=
  mul_nonneg (inv_nonneg.mpr (factor_pos (parameter_pos ha).le n).le)
    (kernel_nonneg (parameter_pos ha).le n i j)

theorem step_swap (α : ℝ) (v w : Vec n) : v ⬝ᵥ step α w = step α v ⬝ᵥ w := by
  rw [← K_step,← K_step,dotProduct_mulVec,← mulVec_transpose,K_symm]

theorem mask_swap (v w : Vec n) : v ⬝ᵥ mask w = mask v ⬝ᵥ w := by
  rw [dotProduct,dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  simp only [mask]
  split <;> simp

def inside (α : ℝ) (n k : ℕ) : Vec n := mask (piece α n k)

theorem inside_next (α : ℝ) (n k : ℕ) :
    inside α n (k+1) = mask (step α (inside α n k)) := by rw [inside,inside,piece]

theorem inside_mask (α : ℝ) (n k : ℕ) : mask (inside α n k) = inside α n k :=
  mask_idem _

theorem inside_nn (ha : α ∈ Ioo (0:ℝ) (1/2)) (n k : ℕ) : 0 ≤ inside α n k := by
  induction k with
  | zero => exact mask_nn (step_pos ha (singles_nonneg n))
  | succ k ih => rw [inside_next];exact mask_nn (step_pos ha ih)

theorem singles_dot (v : Vec n) : singles n ⬝ᵥ v = ∑ i, v (point i) := by
  unfold singles dotProduct
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

theorem end_to_end (α : ℝ) (n k : ℕ) :
    ((n+3:ℕ):ℝ) * term α n (k+1) = inside α n 0 ⬝ᵥ inside α n k := by
  have h : singles n ⬝ᵥ piece α n (k+1) = ((n+3:ℕ):ℝ) * term α n (k+1) := by
    rw [singles_dot]
    simp only [(piece_inv α n (k+1)).common,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,term]
  rw [← h,piece,step_swap,inside,inside,piece]
  rw [mask_swap,mask_swap (mask _),mask_idem]

theorem pair (α : ℝ) (n i j : ℕ) :
    ((n+3:ℕ):ℝ) * term α n (i+j+1) = inside α n i ⬝ᵥ inside α n j := by
  induction i generalizing j with
  | zero => rw [zero_add,end_to_end]
  | succ i ih =>
    rw [show i+1+j = i+(j+1) by omega,ih,inside_next α n j,mask_swap,inside_mask,
      step_swap,inside_next,← mask_swap,inside_mask]

end
end Theory.KitaevPauli.Ring.Hit
