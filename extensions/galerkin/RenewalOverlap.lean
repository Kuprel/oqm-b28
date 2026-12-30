import RenewalMetric

/-!
# Completing the multiplier estimate without an inverse

For q = P y - U y, the secant inequality bounds its squared norm
by a multiple of its pairing with U y. The nonnegative square of
(P-m) times the overlap error plus 2m q finishes the estimate.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Galerkin
noncomputable section

variable {r m P x : ℝ} {y z : Series} {U : Series → Series} {a : Row}

theorem Metric.completion (hu : Metric r m P U) (hr : 0 ≤ r)
    (hm : 0 < m) (hp : m < P) (hy : Weighted r y) (hz : Weighted r z) :
    0 ≤ 4 * (P * pair r z y - pair r z (U y)) * m +
      (P-m)*pair r (z-U y) (z-U y) := by
  let q := P • y - (1:ℝ) • U y
  have ht := hu.stay hy
  have hq : Weighted r q := wsub hr (hy.smul P) (ht.smul 1)
  have he := wsub hr hz ht
  have hs : m*pair r q q ≤ (P-m)*pair r (U y) q := by
    unfold q
    rw [distance hr hy ht, pair_sub ht (hy.smul P) (ht.smul 1), pair_scale, pair_scale,
      pair_comm (U y) y]
    linarith [mul_le_mul_of_nonneg_left (hu.secant hr hp hy) (hm.trans hp).le]
  have hn := sq_nonneg (amp r (((P-m) • (z-U y))- ((-2*m) • q)))
  rw [← pair_self (wsub hr (he.smul _) (hq.smul _)), distance hr he hq,
    sub_pair hz ht hq, show pair r z q = P*pair r z y-pair r z (U y) by
      unfold q; rw [pair_sub hz (hy.smul P) (ht.smul 1), pair_scale, pair_scale]; ring] at hn
  apply nonneg_of_mul_nonneg_left _ (sub_pos.mpr hp)
  linarith [mul_le_mul_of_nonneg_left hs hm.le]

theorem Metric.overlap (hu : Metric r a.m a.P U) (hr : 0 ≤ r)
    (hm : 0 < a.m) (hp : a.m < a.P) (hy : Weighted r y) (hz : Weighted r z)
    (he : AtMost r (a.d*x) (z-U y)) : Overlap a x (amp r z) (pair r z y) := by
  have ht := hu.stay hy
  have hP := hm.trans hp
  let t := pair r (z-U y) (z-U y)*(1/a.m-1/a.P)
  refine ⟨pair r z (z-U y), (a.P*pair r z y-pair r z (U y))/a.P, 0,t,?_,?_,?_,?_⟩
  · rw [mul_assoc]
    exact pair_bound (amp_ball hz) he
  · have he' := pair_bound he he
    have hpos : 0 ≤ 1/a.m-1/a.P := sub_nonneg.mpr (one_div_le_one_div_of_le hm hp.le)
    unfold t
    apply mul_le_mul_of_nonneg_right _ hpos
    linarith
  · unfold t
    have h := hu.completion hr hm hp hy hz
    field_simp
    linarith
  · rw [pair_sub hz hz ht, ← pair_self hz]
    field_simp
    ring

end
end Theory.KitaevCut.Renewal.Galerkin
