import TiltFieldZero

/-!
# The coefficient is invertible and has a nonnegative inverse
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevCut.TiltField
open Matrix Filter Set Join KitaevLimit OneField Split Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i m : ℕ} {t a r s p : ℝ}

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {A : Matrix ι ι ℝ} {F : ℝ → Matrix ι ι ℝ} {b : ℝ} {u v : ι → ℝ}
  {f : (ι → ℝ) → ℝ}

variable [Nonempty ι]

theorem minimum (hn : Neg A) (hw : ∀ i, 0 < u i) (hp : ∀ i, 0 < (A *ᵥ u) i)
    (hv : ∀ i, 0 ≤ (A *ᵥ v) i) : ∀ i, 0 ≤ v i := by
  let q := fun i => v i / u i
  obtain ⟨k,-,hk⟩ := Finset.exists_min_image Finset.univ q Finset.univ_nonempty
  have low (j : ι) : q k * u j ≤ v j := (le_div_iff₀ (hw j)).mp (hk j (Finset.mem_univ _))
  have h : (A *ᵥ v) k ≤ (A *ᵥ (q k • u)) k := by
    apply Finset.sum_le_sum
    intro i _
    rw [Pi.smul_apply,smul_eq_mul]
    by_cases he : k = i
    · subst i
      unfold q
      rw [div_mul_cancel₀ _ (hw _).ne']
    exact mul_le_mul_of_nonpos_left (low i) (hn k i he)
  rw [mulVec_smul,Pi.smul_apply,smul_eq_mul] at h
  have h0 := nonneg_of_mul_nonneg_left ((hv k).trans h) (hp k)
  exact fun i => (mul_nonneg h0 (hw i).le).trans (low i)

theorem regular (hn : Neg A) (hw : ∀ i, 0 < u i) (hp : ∀ i, 0 < (A *ᵥ u) i) :
    IsUnit A.det := by
  rw [isUnit_iff_ne_zero]
  intro hz
  obtain ⟨v,hv,h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  have a := minimum hn hw hp (v := v) (fun i => by rw [h]; exact le_rfl)
  have b := minimum hn hw hp (v := -v) (fun i => by rw [mulVec_neg,h,neg_zero]; exact le_rfl)
  exact hv (funext fun i => le_antisymm (neg_nonneg.mp (b i)) (a i))
end

theorem invertible (ht : 0 < t) (hi : i < n) : IsUnit (slopeAt t n i).det := by
  obtain ⟨w,hp,hq⟩ := weight ht hi
  exact regular (nonpositive t hi) hp hq

theorem inverse_nonneg (ht : 0 < t) (hi : i < n) {v : Cube n → ℝ} (hv : ∀ i, 0 ≤ v i) :
    ∀ x, 0 ≤ ((slopeAt t n i)⁻¹ *ᵥ v) x := by
  obtain ⟨w,hp,hq⟩ := weight ht hi
  apply minimum (nonpositive t hi) hp hq
  rw [mulVec_mulVec,mul_nonsing_inv _ (invertible ht hi),one_mulVec]
  exact hv

def product (t : ℝ) (n i : ℕ) := (slopeAt t n i)⁻¹ * (D t n * D t n)

theorem eigen (ht : 0 < t) (hi : i < n) {v : Cube n → ℝ}
    (hv : Positive (chargeAt t r n i) v 0) :
    product t n i *ᵥ v = (-r) • v := by
  have e := null hv
  rw [add_mulVec,smul_mulVec,add_eq_zero_iff_eq_neg] at e
  rw [product,← mulVec_mulVec,e,mulVec_neg,mulVec_smul,mulVec_mulVec,
    nonsing_inv_mul _ (invertible ht hi),one_mulVec,neg_smul]

end
end Theory.KitaevCut.TiltField
