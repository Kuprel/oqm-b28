import PartialBasisAngle

/-! Choose one rotation by the smallest slope among the two-component vectors. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.PartialBasis
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p h : ℝ} {u v w : V n} {K c b : ℝ}


open Turn MarkedOverlap WeakBond Splice
variable {x : V m} {y : V n}

open WeakArm
variable {R : Mat n} {d : ℝ}

variable {ι : Type}

theorem common [Fintype ι] [Nonempty ι] {f g : ι → ℝ} (hf : ∀ i, 0 < f i)
    (hp : ∀ i j, 0 ≤ f i * f j + g i * g j) :
    ∃ s : ℝ, 0 ≤ s ∧ ∀ i, 0 ≤ f i - s*g i ∧ 0 ≤ g i + s*f i := by
  obtain ⟨k,_,hl⟩ := Finset.exists_min_image Finset.univ (fun j => g j/f j) Finset.univ_nonempty
  by_cases h : 0 ≤ g k
  · refine ⟨0,le_rfl,fun i => ?_⟩
    have a : 0 ≤ g i/f i := (div_nonneg h (hf k).le).trans (hl i (mem_univ i))
    simpa only [zero_mul,sub_zero,add_zero] using
      And.intro (hf i).le ((le_div_iff₀ (hf i)).mp a)
  · refine ⟨-(g k/f k), neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
      (not_le.mp h).le (hf k).le),fun i => ?_⟩
    have hki := (div_le_div_iff₀ (hf k) (hf i)).mp (hl i (mem_univ i))
    have h0 := hf k
    constructor <;> field_simp <;> nlinarith only [hp k i,hki]

theorem together {f g : ι → ℝ} (h : ∀ i, 0 ≤ f i - s*g i ∧ 0 ≤ g i + s*f i)
    (i j : ι) : 0 ≤ f i*f j + g i*g j := by
  apply nonneg_of_mul_nonneg_right _ (show 0 < 1+s^2 by positivity)
  linarith only [mul_nonneg (h i).1 (h j).1,mul_nonneg (h i).2 (h j).2]

def aligned (m n : ℕ) (u : V (n+1+m)) : Prop :=
  (∀ i, 0 < entryAt m n u i false) ∧ ∀ i j,
    0 ≤ entryAt m n u i false * entryAt m n u j false +
      entryAt m n u i true * entryAt m n u j true

theorem find_angle (m n : ℕ) (u : V (n+1+m)) (ha : aligned m n u) :
    ∃ s, 0 ≤ s ∧ clause m n u s := by
  obtain ⟨s,h,hk⟩ := common (g := fun i => entryAt m n u i true) ha.1 ha.2
  exact ⟨s,h,(criterion m n u s).2 hk⟩

theorem all_pairs (m n : ℕ) (u : V (n+1+m)) (h : clause m n u s) (i j : Label m n) :
    0 ≤ entryAt m n u i false * entryAt m n u j false +
      entryAt m n u i true * entryAt m n u j true :=
  together (f := fun i => entryAt m n u i false)
    (g := fun i => entryAt m n u i true) ((criterion m n u s).1 h) i j

theorem limits {f g : ι → ℝ} (hf : ∀ i, 0 < f i)
    (ha : 0 ≤ a) (hab : a*b ≤ 1)
    (lo : ∀ i, -(a * f i) ≤ g i) (hi : ∀ i, g i ≤ b * f i) :
    ∀ i, 0 ≤ f i - a*g i ∧ 0 ≤ g i + a*f i := by
  intro i
  have j := mul_le_mul_of_nonneg_left (hi i) ha
  exact ⟨by linarith only [j,mul_le_mul_of_nonneg_right hab (hf i).le],
    by linarith only [lo i]⟩

end
end Theory.KitaevCut.PartialBasis
