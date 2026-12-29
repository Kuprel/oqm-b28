import ProofAudit
import RiseTotal
import Interval98Bracket
import PrecisionBound
import B28Return
import Cut144

/-!
# Bounds for Open Quantum Problems B28

The first theorem concerns the infinite-volume density of the periodic
Hamiltonian. The two finite theorems concern the separate cut charges.
All numerical inputs to these statements are proved by the imported modules.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Theory.B28
open Filter Set KitaevLimit KitaevPauli KitaevCut
open scoped Topology

/-- Distance from the endpoint of the lower certificate to any later zero. -/
theorem margin {p : ℝ} (hp : p ∈ Icc 0.460135 (1/2 : ℝ)) (hz : densityE p = 0) :
    0.460135 + 2/10^28 < p := by
  have h := SpinRise.covered (α := 0.460135) ⟨by norm_num, le_rfl⟩
  have hi := density_at_zero (α := 0.460135) ⟨by norm_num, by norm_num⟩
    ⟨by linarith [hp.1], hp.2⟩ hz
  have lo := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 0.460135) hp.1 2)
    (density_nonneg (α := 0.460135) ⟨by norm_num, by norm_num⟩)
  by_contra! he
  have u := pow_le_pow_left₀ (sub_nonneg.mpr hp.1)
    (show p-0.460135 ≤ 2/10^28 by linarith) 2
  linarith only [u, lo, h, hi]

/-- The thermodynamic bounds. No assumption about the shape of the zero set is used. -/
theorem bounds :
    (∀ α ∈ Icc (0 : ℝ) (1/2),
      (∃ E : ℕ → ℝ, ∀ n, sumGround (n+3) α (E n)) ∧
      ∀ E : ℕ → ℝ, (∀ n, sumGround (n+3) α (E n)) →
        Tendsto (fun n => E n / ((n+3 : ℕ) : ℝ)) atTop (𝓝 (densityE α))) ∧
    ContinuousOn densityE (Icc 0 (1/2 : ℝ)) ∧
    (∀ α ∈ Icc 0 (0.460135 : ℝ), 1 / 10^55 < densityE α) ∧
    (∀ α ∈ Icc (500/1049 : ℝ) (1/2), densityE α = 0) ∧
    (50000/106383 : ℝ) < 47/100 ∧
    0 ≤ densityE (50000/106383) ∧ densityE (50000/106383) < 195/10^24 ∧
    ∃ p : ℝ, IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p ∧
      0.460135 + 2/10^28 < p ∧ p ≤ 500/1049 ∧ (500/1049 : ℝ) < 0.47664443 ∧
      ∀ x ∈ Icc p (1/2 : ℝ), densityE x < 0.000001474903125 := by
  obtain ⟨p, lo, hp⟩ := SpinRise.covered.least
  have hzero : densityE (500/1049) = 0 := Count.Interval98.zero le_rfl (by norm_num)
  refine ⟨?_, density_continuous, fun _ h => SpinRise.covered h,
    fun _ h => Count.Interval98.zero h.1 h.2, by norm_num, density_nonneg (by norm_num),
    Trial.precise, p, hp, margin ⟨lo.le, hp.1.1.2⟩ hp.1.2, hp.2 ⟨by norm_num, hzero⟩,
    by norm_num, fun _ hx => Trial.Envelope.tighter lo.le hp.1.2 hx⟩
  intro α h
  exact ⟨(KitaevSpin.pauli_estimates α h).1, fun E hE =>
    ((KitaevSpin.pauli_estimates α h).2 E hE).1⟩

/-- A cut with n free bits has n + 1 sites. -/
theorem cuts503 {α : ℝ} {n : ℕ} (hn : n+1 ≤ 503)
    (ha : α ∈ Ico (100000000/215073313 : ℝ) (1/2)) :
    NegativeAt (1/α-2) n ∧ (D (1/α-2) n).det ≠ 0 :=
  Count.Lift.Finite144.couplings503 hn ha.1 ha.2

/-- The point used in the variational bound also admits a longer finite test. -/
theorem cuts2662 {α : ℝ} {n : ℕ} (hn : n+1 ≤ 2662)
    (ha : α ∈ Ico (50000/106383 : ℝ) (1/2)) :
    NegativeAt (1/α-2) n ∧ (D (1/α-2) n).det ≠ 0 := by
  have h : 0 < α := by linarith [ha.1]
  have hp : 0 < 1/α-2 := sub_pos.mpr ((lt_div_iff₀ h).mpr (by linarith [ha.2]))
  have hb : 1/α-2 ≤ 6383/50000 :=
    sub_le_iff_le_add.mpr ((div_le_iff₀ h).mpr (by linarith [ha.1]))
  exact ⟨Count.Lift.negative2662 hn hp hb, Count.Lift.free2662 hn hp hb⟩

end Theory.B28

#audit_theorem Theory.B28.margin
#audit_theorem Theory.B28.bounds
#audit_theorem Theory.B28.cuts503
#audit_theorem Theory.B28.cuts2662
