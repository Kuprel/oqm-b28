import ProofAudit
import Kitaev.Gap.FiniteWindow
import Kitaev.Exponential
import ChainRange
import RingRange

/-! Stronger finite-size estimates from the same certificates as Theorem 5. -/
set_option autoImplicit false
namespace Theory.KitaevGap
open KitaevPauli Set

/-- The site cutoff and gap can be chosen together from the verified list. -/
theorem gap_at {M : ℕ} {δ : ℝ} (w : Ring.gapSchedule M δ) {N : ℕ} [NeZero N] (hN : M ≤ N) :
    ∀ α ∈ Icc (500/1031 : ℝ) (1/2), Separated N α δ := by
  obtain ⟨a,b,u,v,h⟩ := Ring.windows w
  refine h.gap ?_ Ring.ring_noise
    (fun lo hi => Ring.noise_uniform lo hi Ring.noise0000 Ring.noise0220 Ring.noise0400
      Ring.noise0525 Ring.noise0620)
    (fun lo hi => Ring.count_interpolate lo hi
    Ring.count0000 Ring.count0350 Ring.count0620) hN
  rw [show (478/10^4 : ℝ) = (Tables.low : ℝ) by simp only [Tables.low]; norm_num]
  exact Tables.chain_all

/-- Quantitative gaps at eight system sizes, uniformly over the entire interval. -/
theorem gap_bounds (N : ℕ) [NeZero N] (α : ℝ) (h : α ∈ Icc (500/1031 : ℝ) (1/2)) :
    (50000 ≤ N → Separated N α 0.00037) ∧
    (100000 ≤ N → Separated N α 0.00054) ∧
    (150000 ≤ N → Separated N α 0.0006) ∧
    (300000 ≤ N → Separated N α 0.00065) ∧
    (1000000 ≤ N → Separated N α 0.0007) ∧
    (10000000 ≤ N → Separated N α 0.00074) ∧
    (10^8 ≤ N → Separated N α 0.00075) ∧
    (10^9 ≤ N → Separated N α 0.000754) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> intro hn <;> exact gap_at (by simp [Ring.gapSchedule]) hn α h

/-- The improved explicit exponential rate is 1/9601 per half-ring. -/
theorem energy_sharp {α : ℝ} (ha : α ∈ Ico (500/1031 : ℝ) (1/2)) {N : ℕ} [NeZero N]
    (hN : 10^8 ≤ N) {E : ℝ} (hE : sumGround N α E) :
    E ≤ 130*N^2*(2:ℝ)^(-(((N-3)/2 : ℕ) / 9601 : ℝ)) := by
  have hg : Separated N α 0.00075 :=
    gap_at (by simp [Ring.gapSchedule]) hN α ⟨ha.1, ha.2.le⟩
  have h := energy_of_gap (by omega) ⟨lt_of_lt_of_le (by norm_num) ha.1, ha.2⟩ hE
    (by norm_num) hg
  rw [show ∀ x : ℝ, x*0.00075/(36/5+0.00075) = x/9601 by intro x; ring] at h
  exact h

end Theory.KitaevGap

#audit_theorem Theory.KitaevGap.gap_bounds
#audit_theorem Theory.KitaevGap.energy_sharp
