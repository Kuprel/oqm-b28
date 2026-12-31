import SusceptibilityComparison
import WalkPencil

/-!
# Energy estimates for positive semidefinite iteration

Both estimates hold without a gap at the top eigenvalue.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Excursions
open Filter Matrix Join Set KitaevLimit _root_.Theory.KitaevCut.Localization Splice Descent Boundary Susceptibility
open scoped Topology Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}

omit [DecidableEq ι] in
theorem component (v : ι → ℝ) (i : ι) : (v i)^2 ≤ v ⬝ᵥ v := by
  rw [pow_two,dotProduct]
  exact Finset.single_le_sum (f := fun j => v j * v j)
    (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)

theorem shrink (hs : Aᵀ = A) (hp : ∀ v, 0 ≤ v ⬝ᵥ (A *ᵥ v)) (ha : 0 < a)
    (hb : ∀ v, v ⬝ᵥ (A *ᵥ v) ≤ a * (v ⬝ᵥ v)) (v : ι → ℝ) :
    (A *ᵥ v) ⬝ᵥ (A *ᵥ v) ≤ a * (v ⬝ᵥ (A *ᵥ v)) := by
  have h := hp (A *ᵥ v - a • v)
  simp only [mulVec_sub,mulVec_smul,sub_dotProduct,dotProduct_sub,smul_dotProduct,
    dotProduct_smul,smul_eq_mul,symm_dot hs v (A *ᵥ v)] at h
  apply le_of_mul_le_mul_left _ ha
  linarith only [h,hb (A *ᵥ v)]

theorem dissipation (hs : Aᵀ = A) (hp : ∀ v, 0 ≤ v ⬝ᵥ (A *ᵥ v)) (ha : 0 < a)
    (hb : ∀ v, v ⬝ᵥ (A *ᵥ v) ≤ a * (v ⬝ᵥ v)) {v w : ι → ℝ}
    (he : A *ᵥ v = a • w) :
    (v - w) ⬝ᵥ (v - w) ≤ v ⬝ᵥ v - w ⬝ᵥ w := by
  have h := shrink hs hp ha hb v
  rw [he,smul_dotProduct,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    smul_eq_mul] at h
  have h' := le_of_mul_le_mul_left (le_of_mul_le_mul_left h ha) ha
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm w v]
  linarith only [h']

theorem anchored [Nonempty ι] {f v : ι → ℝ} (hn : Neg A) (hc : Conn A)
    (hf : ∀ i, 0 < f i) (hfa : A *ᵥ f = s • f) (hva : A *ᵥ v = s • v)
    (hfu : f ⬝ᵥ f = 1) (hr : f ⬝ᵥ v = r) : v = r • f := by
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ (fun i => v i/f i)
    Finset.univ_nonempty
  let c := v i/f i
  have h : v - c • f = 0 := by
    by_contra ne
    have a : ∀ j, 0 ≤ (v - c • f) j := fun j =>
      sub_nonneg.mpr ((le_div_iff₀ (hf j)).mp (hi j (Finset.mem_univ _)))
    have b : A *ᵥ (v - c • f) = s • (v - c • f) := by
      rw [mulVec_sub,mulVec_smul,hfa,hva,smul_sub,smul_comm c]
    have he := pos_of_nonneg hn hc a ne b i
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,c,div_mul_cancel₀ _ (hf i).ne',
      sub_self,lt_self_iff_false] at he
  rw [sub_eq_zero.mp h,dotProduct_smul,smul_eq_mul,hfu,mul_one] at hr
  rw [sub_eq_zero.mp h,hr]

end
end Theory.KitaevCut.Excursions
