import TrailRoute

/-!
# Cumulative weights and the cost of a flip
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Trail
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Hit Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y α β d : ℝ}
variable {u v : Config n} {T : Finset (Fin (n+3))}

def cost (α : ℝ) := 2*α*(1-2*α)

theorem cost_mem (ha : α ∈ Ioo (0:ℝ) (1/2)) : cost α ∈ Ioo (0:ℝ) 1 :=
  ⟨mul_pos (by linarith [ha.1]) (by linarith [ha.2]),by unfold cost; nlinarith [sq_nonneg (4*α-1)]⟩

def amount (α : ℝ) (n k : ℕ) : Vec n :=
  singles n + mask (Hit.first α 1 n k)

theorem amount_nn (ha : α ∈ Ioo (0:ℝ) (1/2)) (n k : ℕ) : 0 ≤ amount α n k :=
  add_nonneg (singles_nonneg n) (mask_nn (first_nn ha zero_le_one _ _))

theorem amount_mono (ha : α ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) : Monotone (amount α n) :=
  fun _ _ h => add_le_add_right (mask_order (first_mono ha zero_le_one n h)) _

theorem amount_point (α : ℝ) (i : Fin (n+3)) (k : ℕ) : amount α n k (point i) = 1 := by
  rw [amount,Pi.add_apply,single_point,mask_point,add_zero]

theorem amount_next (hu : singles n u = 0) (α : ℝ) (k : ℕ) :
    amount α n (k+1) u = Hit.step α (amount α n k) u := by
  simp [amount,Hit.first,mask,hu]

theorem first_sum (α : ℝ) (n k : ℕ) :
    mask (Hit.first α 1 n k) = ∑ i ∈ Finset.range k, inside α n i := by
  induction k with
  | zero => ext; simp [Hit.first,mask]
  | succ k ih => rw [Finset.sum_range_succ,first_piece,mask_add,ih,one_pow,one_smul,inside]

theorem flip_cost (ha : α ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) :
    cost α / ((n+3:ℕ):ℝ) = (Survival.factor (parameter α) n)⁻¹ * parameter α := by
  have := ha.1
  unfold cost Survival.factor parameter
  field_simp
  ring

theorem step_lower (ha : α ∈ Ioo (0:ℝ) (1/2)) {w : Vec n} (hw : 0 ≤ w)
    (h : ∀ i ∈ T, b ≤ w (turn i u)) :
    (T.card:ℝ) * (cost α / ((n+3:ℕ):ℝ)) * b ≤ Hit.step α w u := by
  have hs := parameter_pos ha
  rw [Hit.step,Pi.smul_apply,smul_eq_mul,kernel_row,flip_cost ha]
  rw [show (T.card:ℝ)*((Survival.factor (parameter α) n)⁻¹ * parameter α)*b =
    (Survival.factor (parameter α) n)⁻¹ * (∑ _ ∈ T, parameter α * b) by
      rw [Finset.sum_const,nsmul_eq_mul];ring]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (factor_pos hs.le _).le)
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
    (fun j _ _ => term_positive hs u j hw))
  refine Finset.sum_le_sum fun i hi => ?_
  have h1 : 0 ≤ w u := hw _
  have h2 : 0 ≤ w (turn i u) := hw _
  apply le_trans (mul_le_mul_of_nonneg_left (h i hi) hs.le)
  apply le_add_of_nonneg_of_le
  · unfold idle
    split <;> positivity
  apply mul_le_mul_of_nonneg_right _ h2
  unfold jump
  split <;> linarith

end
end Theory.KitaevPauli.Ring.Trail
