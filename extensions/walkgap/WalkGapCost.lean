import WalkGapRows
import WalkGapEnergy

/-!
# A quadratic estimate for the truncated sum of marked walks
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevPauli.Ring.WalkGap
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Endpoint Forward
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y w d M θ : ℝ} {l : ℕ}

theorem sites_lb (n : ℕ) : 3 ≤ sites n := by unfold sites; push_cast; linarith

theorem mass_singles (n : ℕ) : ∑ u, singles n u = sites n := by
  unfold singles
  rw [Finset.sum_comm]
  simp [sites]

theorem norm_singles (n : ℕ) : singles n ⬝ᵥ singles n = sites n := by
  simpa [ret_empty,sites] using (no_marks n 0).symm

theorem norm_pos {ι : Type} [Fintype ι] (v : ι → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

theorem norm_test (v : Config n → ℝ) :
    63 * sites n * (v ⬝ᵥ singles n) ≤ v ⬝ᵥ v + (63/2:ℝ)^2 * (sites n)^3 := by
  have h := norm_pos (v - (63/2 * sites n : ℝ) • singles n)
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,smul_dotProduct,
    smul_dotProduct,dotProduct_smul,dotProduct_smul,norm_singles,
    dotProduct_comm (singles n) v] at h
  simp only [smul_eq_mul] at h
  linarith only [h]

theorem small_step (hn : 512 < n+3) (hs : 0 ≤ s) (hb : 1998 * s * sites n ≤ 1)
    (v : Config n → ℝ) :
    63 * (v ⬝ᵥ (kernel s n *ᵥ v)) ≤ 63 * sites n * (v ⬝ᵥ v) -
      2 * (v ⬝ᵥ v) + (21/10) * ((∑ i, v i)^2 / (2:ℝ)^(n+2)) := by
  have h : 0 ≤ (1 - 1998 * s * sites n) * (v ⬝ᵥ v) :=
    mul_nonneg (sub_nonneg.mpr hb) (norm_pos v)
  linarith only [h,ordinary_gap hn v,extra_cost hs v,norm_pos v]

theorem sum_cost (hn : 512 < n+3) (hs : 0 ≤ s) (hb : 1998 * s * sites n ≤ 1)
    (v : Config n → ℝ)
    (mass : (∑ i, v i)^2 / (2:ℝ)^(n+2) ≤ sites n ^ 3)
    (test : sites n * (v ⬝ᵥ v - v ⬝ᵥ singles n) ≤ v ⬝ᵥ (kernel s n *ᵥ v)) :
    v ⬝ᵥ v ≤ 995 * sites n ^ 3 := by
  linarith only [mass,test,small_step hn hs hb v,norm_test v,
    pow_nonneg (sites_pos n).le 3]

end
end Theory.KitaevPauli.Ring.WalkGap
