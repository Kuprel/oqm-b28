import CutTree

/-!
# From the directed edge sum to the square of the charge
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Theory.KitaevCut.Localization
open Matrix Join Filter Set KitaevLimit
open scoped Topology
noncomputable section

variable {n : ℕ} {t c d : ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
  {w x : ι → ℝ} {L K ε : ℝ} {o : ι}

omit [DecidableEq ι] in
theorem weighted_energy (hs : Mᵀ = M) (f : ι → ℝ) (hx : ∀ i, w i * f i = x i) :
    ∑ i, ∑ j, arc M w f i j =
    2 * (x ⬝ᵥ (M *ᵥ x)) - 2 * ∑ i, w i * (f i)^2 * (M *ᵥ w) i := by
  let b (i j : ι) := w i * f i ^ 2 * (M i j * w j)
  have h : ∀ i j, arc M w f i j = 2 * (x i * (M i j * x j)) - b i j - b j i := by
    intro i j
    have h' : M j i = M i j := congrFun (congrFun hs i) j
    unfold b arc
    rw [h',← hx i,← hx j]
    ring
  have hb : ∑ i, w i * (f i)^2 * (M *ᵥ w) i = ∑ i, ∑ j, b i j := by
    simp only [mulVec,dotProduct,Finset.mul_sum,b]
  rw [hb]
  have hf : x ⬝ᵥ (M *ᵥ x) = ∑ i, ∑ j, x i * (M i j * x j) := by
    simp only [mulVec,dotProduct,Finset.mul_sum]
  rw [hf]
  simp only [h,Finset.sum_sub_distrib,← Finset.mul_sum]
  rw [show (∑ i, ∑ j, b j i) = ∑ i, ∑ j, b i j from Finset.sum_comm]
  ring

omit [DecidableEq ι] in
theorem arc_bound (hs : Mᵀ = M) (hw : ∀ i, 0 < w i)
    (hrow : ∀ i, -ε * w i ≤ (M *ᵥ w) i) (f : ι → ℝ)
    (hx : ∀ i, w i * f i = x i) :
    ∑ i, ∑ j, arc M w f i j ≤ 2 * (x ⬝ᵥ (M *ᵥ x) + ε * (x ⬝ᵥ x)) := by
  have h : -ε * (x ⬝ᵥ x) ≤ ∑ i, w i * f i ^ 2 * (M *ᵥ w) i := by
    rw [dotProduct,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← hx i]
    have hi := mul_le_mul_of_nonneg_left (hrow i) (mul_nonneg (hw i).le (sq_nonneg (f i)))
    linarith
  rw [weighted_energy hs f hx]
  linarith

theorem Flow.poincare (v : Flow M w L K o) (hs : Mᵀ = M) (hn : Neg M)
    (hw : ∀ i, 0 < w i) (hk : 0 ≤ K) (hrow : ∀ i, -ε * w i ≤ (M *ᵥ w) i)
    (x : ι → ℝ) :
    ∃ r : ℝ, (x - r • w) ⬝ᵥ (x - r • w) ≤
      L * K * (2 * (x ⬝ᵥ (M *ᵥ x) + ε * (x ⬝ᵥ x))) := by
  let f : ι → ℝ := fun i => x i / w i
  have hx : ∀ i, w i * f i = x i := fun i => mul_div_cancel₀ _ (hw i).ne'
  have hl : 0 ≤ L := le_trans (by positivity) (v.height o)
  refine ⟨f o,le_trans ?_ ((v.bound hn hw hk f).trans
    (mul_le_mul_of_nonneg_left (arc_bound hs hw hrow f hx) (mul_nonneg hl hk)))⟩
  apply le_of_eq
  unfold dotProduct
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  rw [← hx i]
  ring

end
end Theory.KitaevCut.Localization
