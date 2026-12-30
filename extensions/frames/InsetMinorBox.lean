import InsetMinorAccuracy

/-!
# A bound on each matrix coefficient and a definiteness criterion
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Theory.KitaevCut.Inset.Machine.Minor
open Matrix Finset
noncomputable section
variable {I J K : Type} {V W : Matrix I J ℝ} {U : Matrix J K ℝ} {a b : ℝ}

def Box (V : Matrix I J ℝ) (a : ℝ) := ∀ i j, |V i j| ≤ a

theorem Box.weaken (h : Box V a) (hab : a ≤ b) : Box V b :=
  fun i j => (h i j).trans hab

theorem Box.flip (h : Box V a) : Box Vᵀ a := fun i j => h j i

theorem Box.reverse (h : Box (V-W) a) : Box (W-V) a := by
  intro i j
  rw [Matrix.sub_apply,abs_sub_comm]
  exact h i j

theorem Box.plus (h : Box V a) (g : Box W b) : Box (V+W) (a+b) :=
  fun i j => (abs_add_le _ _).trans (add_le_add (h i j) (g i j))

theorem Box.minus (h : Box V a) (g : Box W b) : Box (V-W) (a+b) :=
  fun i j => (abs_sub _ _).trans (add_le_add (h i j) (g i j))

theorem Box.product [Fintype J] (h : Box V a) (g : Box U b) :
    Box (V*U) (Fintype.card J * (a*b)) := by
  intro i k
  rw [Matrix.mul_apply]
  apply (abs_sum_le_sum_abs _ _).trans
  rw [← nsmul_eq_mul,← card_univ]
  apply Finset.sum_le_card_nsmul
  intro j _
  rw [abs_mul]
  exact mul_le_mul (h i j) (g j k) (abs_nonneg _)
    ((abs_nonneg _).trans (h i j))

variable [Fintype I] {A : Matrix I I ℝ}

theorem Box.form (h : Box A a) (ha : 0 ≤ a) (x : I → ℝ) :
    |x ⬝ᵥ A *ᵥ x| ≤ a * (Fintype.card I : ℝ) * (x ⬝ᵥ x) := by
  have cs : (∑ i, |x i|)^2 ≤ (Fintype.card I : ℝ)*(x ⬝ᵥ x) := by
    simpa [dotProduct,sq_abs,pow_two] using
      (sum_mul_sq_le_sq_mul_sq univ (fun _ : I => (1:ℝ)) (fun i => |x i|))
  refine le_trans (b := a * (∑ i, |x i|)^2) ?_ (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left cs ha)
  simp only [Matrix.mulVec,dotProduct,pow_two,Finset.mul_sum,Finset.sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j _
  simp only [abs_mul]
  have e := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (h i j) (abs_nonneg (x j))) (abs_nonneg (x i))
  linarith only [e]

variable [DecidableEq I]

theorem Box.strict (hs : Aᵀ = A) (h : Box (A - b • 1) a) (ha : 0 ≤ a)
    (he : a * (Fintype.card I : ℝ) < b) : A.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ (fun x hx => ?_)
  · exact (conjTranspose_eq_transpose_of_trivial A).trans hs
  have hp := Matrix.dotProduct_star_self_pos_iff.mpr hx
  have hq := (abs_le.mp (h.form ha x)).1
  rw [sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul] at hq
  rw [star_trivial] at hp ⊢
  linarith only [hq,mul_lt_mul_of_pos_right he hp]

end
end Theory.KitaevCut.Inset.Machine.Minor
