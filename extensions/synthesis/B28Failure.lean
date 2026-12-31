import Theorem1
import RiseTotal
import Interval98Bracket
import MeshReturn
import MeshLength
import ProbeInteger
import CrossSizes

/-!
# Finite tests for a return of the periodic energy density

A single ring above one quarter forces a positive proportion of failures
on every sufficiently fine row of the integer test. The index at which
this starts depends only on the measured excess and the number of sites.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Theory.B28
open Filter Set UnsolvedTargets.Kitaev KitaevBound KitaevLimit KitaevPauli
open KitaevPauli.Ring KitaevBlock
open scoped Topology
noncomputable section

variable {p x u E : ℝ} {m d N : ℕ}

/-- The quarter estimate for the original Majorana ground-energy predicate. -/
theorem quarter_ground [NeZero N] (hx : x ∈ Icc 0 (1/2:ℝ)) (hn : 3 ≤ N)
    (he : ground N x E) : |E - N * densityE x| ≤ 1/4 := by
  obtain ⟨n,rfl⟩ : ∃ n, N = n + 3 := ⟨N-3,by omega⟩
  rw [ground_unique he (ring_ground x n)]
  exact Tilt.quarter n hx

theorem periodic_estimates (hx : x ∈ Icc 0 (1/2:ℝ)) :
    (∃ F : ℕ → ℝ, ∀ n, ground (n+3) x (F n)) ∧
    ∀ F : ℕ → ℝ, (∀ n, ground (n+3) x (F n)) →
      Tendsto (fun n => F n / ((n+3:ℕ):ℝ)) atTop (𝓝 (densityE x)) ∧
      ∀ n, |F n - ((n+3:ℕ):ℝ)*densityE x| ≤ 1/4 := by
  exact ⟨⟨ringE x,ring_ground x⟩,fun F h =>
    ⟨ground_limit hx h,fun n => quarter_ground hx (by omega) (h n)⟩⟩

/-- A finite comparison between an individual ring and one row of counts. -/
theorem excess [NeZero N] (hp : PathGap.FirstZero p) (hx : x ∈ Icc p (1/2:ℝ))
    (hn : 3 ≤ N) (he : ground N x E) (hm : 0 < m) :
    968*(m:ℝ)^2*(E - 1/4) < (N:ℝ)*((Probe.missing m:ℝ)+21)^2 := by
  have hl := SpinRise.covered.zero_gt hp.1.1.1 hp.1.2
  have ha : x ∈ Icc 0 (1/2:ℝ) := ⟨hp.1.1.1.trans hx.1,hx.2⟩
  have hq := (abs_le.mp (quarter_ground ha hn he)).2
  have hb := Probe.Mesh.return_bound hp (by linarith only [hl]) hm hx
  have hb' := mul_lt_mul_of_pos_left hb (show 0 < (N:ℝ) by positivity)
  have hq' := mul_le_mul_of_nonneg_left hq (show 0 ≤ 968*(m:ℝ)^2 by positivity)
  linarith only [hb',hq']

/-- An explicit obstruction to the integer condition. -/
theorem failures [NeZero N] (hp : PathGap.FirstZero p) (hx : x ∈ Icc p (1/2:ℝ))
    (hn : 3 ≤ N) (he : ground N x E) (hd : 0 < d)
    (hs : (N:ℝ) ≤ 2*(d:ℝ)^2*(E - 1/4)) (hm : d ≤ m) :
    m ≤ d * Probe.missing m := by
  by_contra! hc
  have ha := excess hp hx hn he (hd.trans_le hm)
  have h1 : (d:ℝ) * (Probe.missing m:ℝ) < (m:ℝ) := by exact_mod_cast hc
  have h2 : (d:ℝ) ≤ m := by exact_mod_cast hm
  have h3 : (d:ℝ)*((Probe.missing m:ℝ)+21) < 22*(m:ℝ) := by linarith
  have h4 := pow_lt_pow_left₀ h3 (by positivity) (by decide : 2 ≠ (0:ℕ))
  have h5 := mul_lt_mul_of_pos_left h4 (show 0 < (N:ℝ) by positivity)
  have h6 := mul_le_mul_of_nonneg_left hs (sq_nonneg (m:ℝ))
  have h7 := mul_lt_mul_of_pos_left ha (show 0 < (d:ℝ)^2 by positivity)
  linarith only [h5,h6,h7]

/-- The spectral statement is uniform in the system size and coupling. -/
theorem gap_and_doublet :
    ∃ δ : ℝ, 0 < δ ∧ ∀ α ∈ Icc (500/1031:ℝ) (1/2), ∀ (N : ℕ) [NeZero N], 2 < N →
      ∀ E : ℝ, sumGround N α E →
        Module.finrank ℂ (Module.End.eigenspace (spinSum N α).toLin' (E:ℂ)) = 2 ∧
        ∀ L : ℝ, L ≠ E → Module.End.HasEigenvalue (spinSum N α).toLin' (L:ℂ) →
          E + δ ≤ L ∧ (10^9 ≤ N → E + 6/10^4 ≤ L) := by
  obtain ⟨δ,hδ,h⟩ := KitaevGap.uniform_gap_range
  exact ⟨δ,hδ,fun α ha N _ hn E he =>
    ⟨doublet_all hn ⟨lt_of_lt_of_le (by norm_num) ha.1,ha.2⟩ he,fun L ne ev =>
      ⟨h α ha N hn E he L ne ev,fun big => KitaevGap.gap_large α ha N big E he L ne ev⟩⟩⟩

end
end Theory.B28
