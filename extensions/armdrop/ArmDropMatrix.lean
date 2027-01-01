import ArmDropTest

/-! A shifted one-pin matrix test with free skew part and two error terms. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Theory.KitaevCut.ArmDrop
open Matrix Filter Set Join KitaevLimit Splice Theory.KitaevCut.Localization
open scoped Topology Real
noncomputable section

variable {n : ℕ} {t a r s p x y K c b : ℝ} {u v : Cube n → ℝ}

def delta (t H : ℝ) (X : Mat n) := arm t n * X - H • X

def target (t K B : ℝ) (n : ℕ) : Mat n :=
  direction n + K • arm t n + B • (1 : Mat n)

def cert (t K B H : ℝ) (X : Mat n) : Prop :=
  (∀ i j, 0 ≤ X i j + X j i) ∧
    ∀ i j, delta t H X i j + delta t H X j i ≤ target t K B n i j

theorem quadratic_nonneg {M : Mat n} (hu : ∀ i, 0 ≤ u i) (h : ∀ i j, 0 ≤ M i j) :
    0 ≤ u ⬝ᵥ (M *ᵥ u) :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hu i)
    (Finset.sum_nonneg fun j _ => mul_nonneg (h i j) (hu j))

theorem paired (M : Mat n) (u : Cube n → ℝ) :
    u ⬝ᵥ ((M+Mᵀ) *ᵥ u) = 2 * (u ⬝ᵥ (M *ᵥ u)) := by
  rw [add_mulVec,dotProduct_add,mulVec_transpose,dotProduct_comm u (u ᵥ* _),
    ← dotProduct_mulVec,two_mul]

theorem delta_form (ht : 0 < t) (hu : Good (arm t n) u s) (H : ℝ) (X : Mat n) :
    u ⬝ᵥ (delta t H X *ᵥ u) = (s-H) * (u ⬝ᵥ (X *ᵥ u)) := by
  rw [delta,sub_mulVec,smul_mulVec,← mulVec_mulVec,dotProduct_sub,
    symm_dot (has_site ht n).choose_spec.dsym,hu.eig,smul_dotProduct,
    dotProduct_smul,smul_eq_mul,smul_eq_mul,sub_mul]

theorem target_form (hu : Good (arm t n) u s) (K B : ℝ) :
    u ⬝ᵥ (target t K B n *ᵥ u) = slope u + K*s + B := by
  rw [target,add_mulVec,add_mulVec,smul_mulVec,smul_mulVec,hu.eig,one_mulVec]
  simp only [dotProduct_add,dotProduct_smul,hu.unit,smul_eq_mul,mul_one,slope]

theorem cert_bound {B H : ℝ} {X : Mat n} (ht : 0 < t) (hu : Good (arm t n) u s)
    (hs : H ≤ s) (hx : cert t K B H X) :
    -K*s-B ≤ slope u := by
  have h₁ : 0 ≤ u ⬝ᵥ ((X+Xᵀ) *ᵥ u) := quadratic_nonneg hu.nonneg hx.1
  have h₂ : 0 ≤ u ⬝ᵥ ((target t K B n - (delta t H X + (delta t H X)ᵀ)) *ᵥ u) :=
    quadratic_nonneg hu.nonneg fun i j => sub_nonneg.mpr (hx.2 i j)
  rw [sub_mulVec,dotProduct_sub,target_form hu,paired,delta_form ht hu] at h₂
  rw [paired] at h₁
  linarith only [h₂,mul_nonneg (sub_nonneg.mpr hs) h₁]

theorem single_of_matrices
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
    (K B H : ℝ) (hb : ∃ᶠ n in atTop, ∀ t ∈ band, ∃ X : Mat n, cert t K B H X) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  apply single hp K B H
  refine hb.mono fun n hn t ht u s hu hs => ?_
  obtain ⟨X,hX⟩ := hn t ht
  exact cert_bound (lt_trans (by norm_num) ht.1) hu hs.le hX

end
end Theory.KitaevCut.ArmDrop
