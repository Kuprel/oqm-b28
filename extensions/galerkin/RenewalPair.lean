import RenewalSquare

/-!
# The multiplier pairing on the weighted space

Write the inner product as a sum over individual words. The norm
estimates over finite sets of words give absolute convergence and
Cauchy–Schwarz.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Galerkin
open Lengths Finset
noncomputable section

def coord (r : ℝ) (u : Series) (w : Word) := r^w.length * u w
def pair (r : ℝ) (u v : Series) : ℝ := ∑' w, coord r u w * coord r v w

variable {r x y : ℝ} {u v z : Series} {j : ℕ}

theorem pair_finite (hu : AtMost r x u) (hv : AtMost r y v) (s : Finset Word) :
    ∑ w ∈ s, |coord r u w * coord r v w| ≤ x*y := by
  simp only [abs_mul]
  apply (Real.sum_mul_le_sqrt_mul_sqrt s (fun w => |coord r u w|) (fun w => |coord r v w|)).trans
  simp only [sq_abs]
  exact mul_le_mul (Real.sqrt_le_iff.mpr ⟨hu.nonneg,hu.words s⟩)
    (Real.sqrt_le_iff.mpr ⟨hv.nonneg,hv.words s⟩) (Real.sqrt_nonneg _) hu.nonneg

theorem pair_summable (hu : Weighted r u) (hv : Weighted r v) :
    Summable (fun w => coord r u w * coord r v w) :=
  (summable_of_sum_le (fun _ => abs_nonneg _) (pair_finite (amp_ball hu) (amp_ball hv))).of_abs

theorem pair_bound (hu : AtMost r x u) (hv : AtMost r y v) : pair r u v ≤ x*y := by
  apply (pair_summable hu.weighted hv.weighted).tsum_le_of_sum_le
  intro s
  exact (sum_le_sum fun _ _ => le_abs_self _).trans (pair_finite hu hv s)

theorem pair_abs (hu : AtMost r x u) (hv : AtMost r y v) : |pair r u v| ≤ x*y := by
  have h := pair_bound hu.neg hv
  have he : pair r (-u) v = -pair r u v := by
    simp [pair, coord, tsum_neg]
  rw [he] at h
  exact abs_le.mpr ⟨neg_le.mp h, pair_bound hu hv⟩

theorem pair_add (hu : Weighted r u) (hv : Weighted r v) (hz : Weighted r z) :
    pair r u (v+z) = pair r u v + pair r u z := by
  unfold pair
  rw [← (pair_summable hu hv).tsum_add (pair_summable hu hz)]
  simp [coord, _root_.mul_add]

theorem pair_sub (hu : Weighted r u) (hv : Weighted r v) (hz : Weighted r z) :
    pair r u (v-z) = pair r u v - pair r u z := by
  unfold pair
  rw [← (pair_summable hu hv).tsum_sub (pair_summable hu hz)]
  simp [coord, _root_.mul_sub]

theorem pair_zero (r : ℝ) (hs : Short j u) (hu : Step u) (hz : read j v = 0) :
    pair r u v = 0 := by
  unfold pair
  refine Eq.trans (tsum_congr (g := fun _ : Word => (0 : ℝ)) ?_) (by simp)
  intro w
  by_cases hm : w ∈ grid j
  · have hh : v w = 0 := congrFun hz ⟨w,hm⟩
    simp [coord, hh]
  have h0 : u w = 0 := by
    by_cases hw : depth j ≤ w.length
    · exact hs w hw
    by_cases he : w = []
    · exact he.symm ▸ hu.empty
    have hn : sign w ≠ 1 := fun eq => hm (mem_grid.mpr ⟨lt_of_not_ge hw, eq, he⟩)
    have hg : sign w * u w = u w := congrFun hu.even w
    exact (mul_eq_zero.mp (show (sign w - 1)*u w = 0 by linarith)).resolve_left (sub_ne_zero.mpr hn)
  simp [coord,h0]

theorem pair_self (hu : Weighted r u) : pair r u u = amp r u ^ 2 := by
  rw [amp, Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)]
  have hw : Summable (fun w => point r u w) := by
    simpa [point, coord, pow_two] using pair_summable hu hu
  have he := (hw.hasSum.tsum_fiberwise List.length).tsum_eq
  unfold pair
  simp only [coord, ← pow_two]
  change ∑' w, point r u w = _
  rw [← he]
  apply tsum_congr
  intro n
  rw [← level_sum]
  have hp : (List.length : Word → ℕ) ⁻¹' {n} = (level n : Set Word) := by ext; simp
  rw [hp]
  exact Finset.tsum_subtype (level n) (point r u)

end
end Theory.KitaevCut.Renewal.Galerkin
