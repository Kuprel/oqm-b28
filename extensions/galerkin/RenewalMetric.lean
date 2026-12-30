import RenewalPair

/-!
# The right multiplier and the overlap error

The proof uses only the symmetric form of the multiplier and its
two quadratic bounds. In particular it does not require a construction
of its inverse on the weighted space.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Galerkin
noncomputable section

variable {r m P : ℝ} {u v z : Series} {U : Series → Series}

theorem pair_comm (u v : Series) : pair r u v = pair r v u := by
  unfold pair
  exact tsum_congr fun _ => mul_comm _ _

theorem pair_scale (r s : ℝ) (u v : Series) :
    pair r u (s • v) = s * pair r u v := by
  rw [pair, pair, ← tsum_mul_left]
  apply tsum_congr
  intro w
  simp only [coord, Pi.smul_apply, smul_eq_mul]
  ring

theorem scale_pair (r s : ℝ) (u v : Series) :
    pair r (s • u) v = s * pair r u v := by
  rw [pair_comm, pair_scale, pair_comm u v]

theorem sub_pair (hu : Weighted r u) (hv : Weighted r v) (hz : Weighted r z) :
    pair r (u-v) z = pair r u z - pair r v z := by
  rw [pair_comm, pair_sub hz hu hv, pair_comm z u, pair_comm z v]

theorem wsub (hr : 0 ≤ r) (hu : Weighted r u) (hv : Weighted r v) :
    Weighted r (u-v) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ v]
  exact hu.add (hv.smul _) hr

structure Metric (r m P : ℝ) (U : Series → Series) : Prop where
  stay : ∀ {u}, Weighted r u → Weighted r (U u)
  sym : ∀ {u v}, Weighted r u → Weighted r v → pair r (U u) v = pair r u (U v)
  lo : ∀ {u}, Weighted r u → m * pair r u u ≤ pair r (U u) u
  hi : ∀ {u}, Weighted r u → pair r (U u) u ≤ P * pair r u u

theorem Metric.form (hu : Metric r m P U) (hr : 0 ≤ r) (hv : Weighted r v)
    (s t : ℝ) :
    pair r (U (s • v - t • U v)) (s • v - t • U v) =
      s^2 * pair r v (U v) - 2*s*t * pair r (U v) (U v) +
      t^2 * pair r (U (U v)) (U v) := by
  have ht := hu.stay hv
  have hw := wsub hr (hv.smul s) (ht.smul t)
  rw [pair_sub (hu.stay hw) (hv.smul s) (ht.smul t), pair_scale, pair_scale,
    hu.sym hw hv, hu.sym hw ht, sub_pair (hv.smul s) (ht.smul t) ht,
    sub_pair (hv.smul s) (ht.smul t) (hu.stay ht)]
  simp only [scale_pair]
  rw [← hu.sym hv ht, pair_comm (U v) (U (U v))]
  ring

theorem distance (hr : 0 ≤ r) (hu : Weighted r u) (hv : Weighted r v)
    (s t : ℝ) :
    pair r (s • u - t • v) (s • u - t • v) =
      s^2 * pair r u u - 2*s*t * pair r u v + t^2 * pair r v v := by
  have hw := wsub hr (hu.smul s) (hv.smul t)
  rw [pair_sub hw (hu.smul s) (hv.smul t), pair_scale, pair_scale,
    sub_pair (hu.smul s) (hv.smul t) hu, sub_pair (hu.smul s) (hv.smul t) hv]
  simp only [scale_pair]
  rw [pair_comm v u]
  ring

/-- Add the lower test at (P-U)v to the upper test at (m-U)v. -/
theorem Metric.secant (hu : Metric r m P U) (hr : 0 ≤ r) (hmp : m < P)
    (hv : Weighted r v) :
    m*P*pair r v v + pair r (U v) (U v) ≤ (m+P)*pair r v (U v) := by
  have ht := hu.stay hv
  have hl := hu.lo (wsub hr (hv.smul P) (ht.smul 1))
  have hh := hu.hi (wsub hr (hv.smul m) (ht.smul 1))
  rw [hu.form hr hv, distance hr hv ht] at hl hh
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hmp)
  linarith

end
end Theory.KitaevCut.Renewal.Galerkin
