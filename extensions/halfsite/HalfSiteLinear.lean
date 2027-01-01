import HalfSiteTest

/-!
# Linear inequalities that exclude the required second eigenvector
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevCut.HalfSite
open Matrix Filter Set Join KitaevLimit OneField Split TiltField Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i m : ℕ} {t a r s p : ℝ}

section
variable {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
variable {A : Matrix ι ι ℝ} {y c q : ι → ℝ}

theorem separate (hc : ∀ j, 0 ≤ c j) (hy : ∀ j, 0 < (y + Aᵀ *ᵥ c) j)
    (hq : ∀ j, 0 < q j) (h : ∀ j, (A *ᵥ q) j ≤ 0) :
    0 < y ⬝ᵥ q := by
  have h1 := overlap hq hy
  have h2 : c ⬝ᵥ (A *ᵥ q) ≤ 0 :=
    Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hc j) (h j)
  rw [add_dotProduct,mulVec_transpose,← dotProduct_mulVec] at h1
  exact lt_of_lt_of_le h1 (add_le_of_nonpos_right h2)
end

def inequalities (n : ℕ) : Prop :=
  ∀ t ∈ Ioo (firstRoot (n+1)) (lastRoot (n+1)), ∀ u, Good (D t (n+1)) u 0 →
    ∀ i : ℕ, 0 < i → i < n+1 → ∃ c, (∀ j, 0 ≤ c j) ∧
      ∀ j, 0 < (dualRow n i u + (small t n i)ᵀ *ᵥ c) j

theorem obstruction (h : inequalities n) : ¬ collision n := by
  rintro ⟨t,ht,i,hp,hi,u,hu,s,hs,x,q,_,hq,_,_,eq,_,_,h0⟩
  obtain ⟨c,hc,hc'⟩ := h t ht u hu i hp hi
  apply (separate hc hc' hq _).ne' h0
  intro j
  rw [eq,Pi.smul_apply,smul_eq_mul]
  exact mul_nonpos_of_nonpos_of_nonneg hs.le (hq j).le

theorem linear (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (h : ∃ᶠ n in atTop, inequalities n) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  by_contra fail
  obtain ⟨_,ok,bad⟩ := (h.and_eventually (HalfSite.necessary hp fail)).exists
  exact obstruction ok bad

end
end Theory.KitaevCut.HalfSite
