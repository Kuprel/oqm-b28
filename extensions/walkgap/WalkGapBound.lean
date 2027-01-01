import WalkGapMoment
import WalkGapVolume

/-!
# Finite-length bound on the first moment of singleton returns
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevPauli.Ring.WalkGap
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Endpoint Forward
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y w d M θ : ℝ} {l : ℕ}

theorem accum_norm (hn : 512 < n+3) (hs : 0 ≤ s)
    (hb : 1998 * s * sites n ≤ 1) (hk : k ≤ 100*(n+3)^2) :
    accum s n k ⬝ᵥ accum s n k ≤ 995 * sites n ^ 3 := by
  refine sum_cost hn hs hb _ ?_ (accum_test hs n k)
  have ha : 0 ≤ ∑ u, accum s n k u :=
    Finset.sum_nonneg fun u _ => accum_positive hs n k u
  exact le_trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ ha
    (accum_mass hs n k) 2) (by positivity)) (uniform_volume hn hs hb hk)

theorem moment_bound (hn : 512 < n+3) (hs : 0 ≤ s)
    (hb : 1998 * s * sites n ≤ 1) (hk : k ≤ 100*(n+3)^2) :
    ∑ l ∈ Finset.range k, ((l:ℝ)+1)*evaluated s n l ≤ 995 * sites n ^ 2 := by
  apply le_of_mul_le_mul_left _ (sites_pos n)
  exact (return_moment hs n k).trans ((accum_norm hn hs hb hk).trans_eq (by ring))

theorem moment_counts (hn : 512 < n+3) (hs : 0 ≤ s)
    (hb : 1998 * s * sites n ≤ 1) (hk : k ≤ 100*(n+3)^2) :
    ∑ l ∈ Finset.range k, ((l:ℝ)+1) *
      (∑ i ∈ Finset.range (l+1), (ret n l i : ℝ) / sites n^(l+1) * s^i)
    ≤ 995 * sites n ^ 2 := by
  simpa only [evaluated,D_ratio] using moment_bound hn hs hb hk

end
end Theory.KitaevPauli.Ring.WalkGap
