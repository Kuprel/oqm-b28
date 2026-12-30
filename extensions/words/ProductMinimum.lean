import CutDirection

/-!
# A closed cone contains the simple lowest eigenvector

The argument selects the unit vector of largest overlap with the desired
eigenvector. Subtracting the shifted square preserves the overlap and
improves it after normalization unless this vector already minimizes
the energy.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Theory.KitaevCut.Products
open _root_.Theory.KitaevCut.Localization Filter Matrix Set KitaevLimit
open scoped Topology Real
noncomputable section

variable {m n k i j : ℕ} {a b r s t c d p : ℝ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {A H T : Matrix ι ι ℝ} {u v w : ι → ℝ} {L : Set (ι → ℝ)}

theorem slope (h : ∀ x : ℝ, d ≤ x → c ≤ 2*x*b) : 0 ≤ b := by
  by_contra! hb
  let x := max d (c/(2*b)+1)
  have hx := h x (le_max_left _ _)
  have hq : c/(2*b) < x := lt_of_lt_of_le (by linarith : c/(2*b)<c/(2*b)+1)
    (le_max_right _ _)
  have he := (div_lt_iff_of_neg (show 2*b < 0 by linarith)).mp hq
  linarith

theorem vanish (hs : Hᵀ = H) (hp : ∀ y, 0 ≤ y ⬝ᵥ (H *ᵥ y))
    (hv : v ⬝ᵥ (H *ᵥ v) ≤ 0) : H *ᵥ v = 0 := by
  have he := le_antisymm hv (hp v)
  let w := H *ᵥ v
  have h : 0 ≤ -(w ⬝ᵥ w) := by
    apply slope (d := 0) (c := -(w ⬝ᵥ (H *ᵥ w)))
    intro x _
    have ht := hp (x • v - w)
    have hw : v ⬝ᵥ (H *ᵥ w) = w ⬝ᵥ w := symm_dot hs _ _
    simp only [mulVec_sub,mulVec_smul,sub_dotProduct,dotProduct_sub,smul_dotProduct,
      dotProduct_smul,smul_eq_mul,he,hw] at ht
    change 0 ≤ x * (x * 0 - w ⬝ᵥ w) - (x * (w ⬝ᵥ w) - w ⬝ᵥ (H *ᵥ w)) at ht
    linarith
  exact dot_self_eq_zero' (le_antisymm (neg_nonneg.mp h) (dot_self_nonneg w))

theorem proportional [Nonempty ι] (hn : Neg H) (hc : Conn H)
    (hp : ∀ i, 0 < u i) (hu : H *ᵥ u = 0) (hv : H *ᵥ v = 0) :
    ∃ a : ℝ, v = a • u := by
  obtain ⟨x,_,hx⟩ := Finset.exists_min_image Finset.univ (fun i => v i/u i) Finset.univ_nonempty
  let a := v x/u x
  refine ⟨a,sub_eq_zero.mp ?_⟩
  by_contra hne
  refine absurd (pos_of_nonneg hn hc (E := 0) (fun y => ?_) hne ?_ x) ?_
  · have := (le_div_iff₀ (hp y)).mp (hx y (Finset.mem_univ _))
    simpa [a] using this
  · rw [mulVec_sub,hv,mulVec_smul,hu,smul_zero,sub_zero,zero_smul]
  · simp [a,div_mul_cancel₀ _ (hp x).ne']


end
end Theory.KitaevCut.Products
