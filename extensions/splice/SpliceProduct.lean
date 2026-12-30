import SpliceTwin
import SpliceEigen

/-!
# The positive eigenvector at the separated junction
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Theory.KitaevCut.Splice
open Matrix Join Set KitaevLimit
open scoped Topology Real
noncomputable section

variable {m n : ℕ} {e s t r : ℝ}

def entry : Bool → ℝ := fun i => if i then 1 else √2 + 1

theorem interface (i : Bool) :
    (X *ᵥ entry) i + (Z *ᵥ entry) i = √2 * entry i := by
  cases i <;> norm_num [entry,mulVec,dotProduct,X,Z,Fintype.sum_bool]
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

def tensor (u : Cube m → ℝ) (z : Bool → ℝ) (v : Cube n → ℝ) : Cube (n+1+m) → ℝ :=
  fun i => let p := (pack n m).symm i
           u p.1 * z p.2.1 * v p.2.2

theorem tensor_at (u : Cube m → ℝ) (v : Cube n → ℝ) (z : Bool → ℝ)
    (x : Cube m) (i : Bool) (y : Cube n) :
    tensor u z v (pack n m (x,i,y)) = u x * z i * v y := by
  simp [tensor]

theorem tensor_mul (A : Mat m) (S : Bit) (B : Mat n)
    (u : Cube m → ℝ) (z : Bool → ℝ) (v : Cube n → ℝ) :
    box A S B *ᵥ tensor u z v = tensor (A *ᵥ u) (S *ᵥ z) (B *ᵥ v) := by
  ext a
  obtain ⟨⟨x,i,y⟩,rfl⟩ := (pack n m).surjective a
  rw [tensor_at,mulVec,dotProduct,← Equiv.sum_comp (pack n m)]
  simp only [Fintype.sum_prod_type,box_at,tensor_at,mulVec,dotProduct,Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x' _
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro y' _
  ring

theorem separated (he : 0 < e) {u : Cube n → ℝ} (hu : Good (arm e n) u s) :
    ∃ w, Good (split e n) w (√2 * s) ∧ ∀ i, 0 < w i := by
  obtain ⟨v,hv,vp⟩ := twin he hu
  have hp : ∀ i, 0 < tensor u entry v i := by
    intro i
    obtain ⟨⟨x,j,y⟩,rfl⟩ := (pack n n).surjective i
    rw [tensor_at]
    refine mul_pos (mul_pos (arm_positive he hu x) ?_) (vp y)
    cases j <;> simp [entry]
    positivity
  apply positive_good (split_tr he n) (split_neg he n) hp
  rw [split,add_mulVec,tensor_mul,tensor_mul,one_mulVec,one_mulVec,hu.eig,hv.eig]
  ext a
  obtain ⟨⟨x,i,y⟩,rfl⟩ := (pack n n).surjective a
  simp only [Pi.add_apply,Pi.smul_apply,tensor_at,smul_eq_mul]
  linear_combination (s * u x * v y) * interface i

end
end Theory.KitaevCut.Splice
