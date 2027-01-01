import CutDirection

/-!
# Comparison with the positive null vector at one distinguished coordinate
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Theory.KitaevCut.Barrier
open Matrix Finset Set KitaevLimit Theory.KitaevCut.Localization
noncomputable section
variable {n : ℕ} {a b c d e s t k r : ℝ} {u v w z y : Cube n → ℝ}

section
variable {ι : Type} [Fintype ι] {M : Matrix ι ι ℝ} {f x : ι → ℝ}

theorem pin (hn : Neg M) (hx : ∀ i, 0 < x i) (hk : M *ᵥ x = 0) (o : ι)
    (hf : ∀ i, i ≠ o → (M *ᵥ f) i < 0) (i : ι) : f i ≤ f o / x o * x i := by
  obtain ⟨j,_,hj⟩ := univ.exists_max_image (fun a => f a / x a) ⟨o,mem_univ _⟩
  have h (a : ι) : f a ≤ f j / x j * x a :=
    (div_le_iff₀ (hx a)).mp (hj a (mem_univ a))
  suffices j = o by simpa only [this] using h i
  by_contra ne
  have hz : (M *ᵥ ((f j / x j) • x)) j = 0 := by
    rw [mulVec_smul,hk,smul_zero]; rfl
  have le : (M *ᵥ ((f j / x j) • x)) j ≤ (M *ᵥ f) j := by
    change ∑ a, M j a * (f j / x j * x a) ≤ ∑ a, M j a * f a
    apply sum_le_sum
    intro a _
    by_cases e : j = a
    · subst a
      rw [div_mul_cancel₀ _ (hx j).ne']
    · exact mul_le_mul_of_nonpos_left (h a) (hn j a e)
  exact (hf j ne).not_ge (hz ▸ le)

theorem squeeze (hn : Neg M) (hx : ∀ i, 0 < x i) (hk : M *ᵥ x = 0) (o : ι)
    {w z : ι → ℝ} (hw : 0 < w o) (hz : z o = 0)
    (hl : ∀ i, i ≠ o → (M *ᵥ (w-z)) i < 0)
    (hr : ∀ i, i ≠ o → 0 < (M *ᵥ (w+z)) i) :
    ∃ r : ℝ, 0 < r ∧ ∀ i, |(r • x - w) i| ≤ z i := by
  have hp : ∀ i, i ≠ o → (M *ᵥ (-(w+z))) i < 0 := by
    intro i hi
    rw [mulVec_neg,Pi.neg_apply]
    exact neg_neg_of_pos (hr i hi)
  refine ⟨w o / x o,div_pos hw (hx o),fun i => ?_⟩
  have l := pin hn hx hk o hl i
  have h := pin hn hx hk o hp i
  simp only [Pi.sub_apply,Pi.add_apply,Pi.neg_apply,hz,sub_zero,add_zero,neg_div,neg_mul] at l h
  rw [abs_le,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  constructor <;> linarith

end

end
end Theory.KitaevCut.Barrier
