import RenewalPasses

/-!
# Passing the lower bound to the full graph domain

Only a commutator with the length taper needs to be bounded.
The derivative itself is allowed to be unbounded.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Galerkin
open Filter Topology Finset
noncomputable section

def amp (r : ℝ) (u : Series) := Real.sqrt (∑' n, (r^n * size n u)^2)

variable {e r D M c : ℝ} {W u : Series} {Φ : Series → Series}

theorem amp_nonneg (r : ℝ) (u : Series) : 0 ≤ amp r u := Real.sqrt_nonneg _

theorem amp_ball (h : Weighted r u) : AtMost r (amp r u) u := by
  refine ⟨amp_nonneg _ _, fun s => ?_⟩
  rw [amp, Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)]
  exact h.sum_le_tsum s (fun _ _ => sq_nonneg _)

theorem amp_le (h : AtMost r c u) : amp r u ≤ c :=
  Real.sqrt_le_iff.mpr ⟨h.nonneg, h.weighted.tsum_le_of_sum_le h.bound⟩

theorem amp_pos (hr : 1 < r) (h : Weighted r u) (hu : u ≠ 0) : 0 < amp r u := by
  refine lt_of_not_ge fun hn => hu (ball_zero hr ?_)
  exact (amp_ball h).enlarge hn

theorem Tests.zero (ht : Tests r Φ) : Φ 0 = 0 := by
  have hb := (AtMost.zero r (le_refl 0)).weighted
  have h := ht.add hb hb
  rw [add_zero] at h
  exact (add_left_cancel (show Φ 0 + Φ 0 = Φ 0 + 0 by rw [add_zero]; exact h.symm))

theorem Even.finite (he : Even e r M W Φ) (ht : Tests r Φ)
    {j : ℕ} (hs : Short j u) (hp : Step u) (hb : AtMost r c (derivG e W u)) :
    AtMost r (M*c) u := by
  refine he hs hp hb.neg ?_
  rw [neg_add_cancel, ht.zero]
  rfl

theorem lower (hr : 1 < r) (ht : Tests r Φ) (he : Even e r M W Φ)
    (hl : Local r D (derivG e W)) : Newton.Lower e r M W := by
  intro c u hp hw hb
  obtain ⟨x,hx⟩ := hw.bounded
  have ht' (j : ℕ) : AtMost r (M * (D*x/J j^2+c)) (trim j u) := by
    have hz := (hl j hx).add (trim_bound j hb) (by linarith)
    rw [sub_add_cancel] at hz
    exact he.finite ht (trim_short j _) (trim_step _ hp) hz
  have hz := ((sq_limit (D*x)).add_const c).const_mul M
  rw [zero_add] at hz
  exact ball_limit (trim_along tendsto_id (tendsto_const_nhds (x := u))) hz ht'

end
end Theory.KitaevCut.Renewal.Galerkin
