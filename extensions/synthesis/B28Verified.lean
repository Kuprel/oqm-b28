import B28Squares
import OpenBracket43
import CrossWindow

/-!
# Periodic supersymmetry restoration and the remaining integer condition

The bound on the first zero and both finite-size estimates are unconditional.
The interval question appears as an equivalence and remains open.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Theory.B28
open Filter Set UnsolvedTargets.Kitaev KitaevBound KitaevLimit KitaevPauli
open KitaevPauli.Ring KitaevBlock KitaevCut.Inset.WindowCertified
open scoped Topology
noncomputable section

/-- The comparison with the closed positive-density interval gives a
small strict margin even at its right endpoint. -/
theorem lower_strict {p : ℝ} (hp : PathGap.FirstZero p) : 0.460135 + 2/10^28 < p := by
  have hn := SpinRise.covered.zero_gt hp.1.1.1 hp.1.2
  have h := SpinRise.covered (α := 0.460135) ⟨by norm_num,le_rfl⟩
  have hi := density_at_zero (α := 0.460135) ⟨by norm_num,by norm_num⟩ hp.1.1 hp.1.2
  have lo := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.460135) hn.le 2)
    (density_nonneg (α := 0.460135) ⟨by norm_num,by norm_num⟩)
  by_contra! he
  have hu := pow_le_pow_left₀ (sub_nonneg.mpr hn.le)
    (show p-0.460135 ≤ 2/10^28 by linarith only [he]) 2
  linarith only [hu,lo,h,hi]

/-- The same numerical bound holds at both specified couplings. -/
theorem finite_pair {p a : ℝ} (hp : PathGap.FirstZero p)
    (ha : a = p ∨ a = 100000/212943) (N : ℕ) [NeZero N] (hn : 4 ≤ N)
    (E : ℝ) (he : ground N a E) :
    0 < E ∧ E < 0.152468363 ∧ (503 ≤ N → 0 < E / N ∧ E / N < 0.000303118018) := by
  rcases ha with rfl | rfl
  · have hu := first_strict hp
    have hl := lower_strict hp
    have hh := Interference.least_zero_bound hp hn he
    exact ⟨hh.1,hh.2.2,fun h => (Interference.near_046961
      ⟨by linarith only [hl],by linarith only [hu]⟩ hp.1.2 hu.le h he).2.2⟩
  · have hh := Interference.at_point hn he
    exact ⟨hh.1,hh.2.2,fun h => (Interference.from_503 h he).2.2⟩

/-- A concrete counterexample anywhere to the right of the certified point
would refute the integer criterion with an explicit scale. -/
theorem explicit_obstruction {x E : ℝ} {d N : ℕ} [NeZero N]
    (hx : x ∈ Icc (100000/212943:ℝ) (1/2)) (hn : 3 ≤ N) (he : ground N x E)
    (hd : 0 < d) (hs : (N:ℝ) ≤ 2*(d:ℝ)^2*(E - 1/4)) :
    (∀ m ≥ d, m ≤ d * Probe.missing m) ∧ ¬ sparse := by
  obtain ⟨p,hp,_⟩ := least_zero
  have h := fun m hm => failures hp ⟨(first_strict hp).le.trans hx.1,hx.2⟩ hn he hd hs (m := m) hm
  exact ⟨h,fun s => sparse_iff.mp s ⟨d,hd,h⟩⟩

/-- Combined theorem in the periodic ground-energy formulation. -/
theorem verified :
    ContinuousOn densityE (Icc 0 (1/2:ℝ)) ∧
    (∀ x ∈ Icc 0 (1/2:ℝ),
      (∃ F : ℕ → ℝ, ∀ n, ground (n+3) x (F n)) ∧
      ∀ F : ℕ → ℝ, (∀ n, ground (n+3) x (F n)) →
        Tendsto (fun n => F n / ((n+3:ℕ):ℝ)) atTop (𝓝 (densityE x)) ∧
        ∀ n, |F n - ((n+3:ℕ):ℝ)*densityE x| ≤ 1/4) ∧
    (∀ x ∈ Icc 0 (0.460135:ℝ), 1/10^55 < densityE x) ∧
    (∀ x ∈ Icc (500/1049:ℝ) (1/2), densityE x = 0) ∧
    (∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Icc (100000/212943-δ) (100000/212943+δ),
      x ∈ Ioo 0 (1/2:ℝ) ∧ densityE x = 0) ∧
    (∃ γ : ℝ, 0 < γ ∧ ∀ x ∈ Icc (500/1031:ℝ) (1/2), ∀ (N : ℕ) [NeZero N], 2 < N →
      ∀ E : ℝ, sumGround N x E →
        Module.finrank ℂ (Module.End.eigenspace (spinSum N x).toLin' (E:ℂ)) = 2 ∧
        ∀ L : ℝ, L ≠ E → Module.End.HasEigenvalue (spinSum N x).toLin' (L:ℂ) →
          E + γ ≤ L ∧ (10^9 ≤ N → E + 6/10^4 ≤ L)) ∧
    ∃ p : ℝ, IsLeast {x : ℝ | x ∈ Icc 0 (1/2:ℝ) ∧ densityE x = 0} p ∧
      0.460135 + 2/10^28 < p ∧ p < 100000/212943 ∧ p < 0.46961 ∧ p < 0.47 ∧
      (∀ x, 0 ≤ x → x < p → 0 < densityE x) ∧
      (∀ a : ℝ, a = p ∨ a = 100000/212943 →
        ∀ (N : ℕ) [NeZero N], 4 ≤ N → ∀ E : ℝ, ground N a E →
          0 < E ∧ E < 0.152468363 ∧ (503 ≤ N → 0 < E / N ∧ E / N < 0.000303118018)) ∧
      (∀ x ∈ Icc p (1/2:ℝ), ∀ m : ℕ, 0 < m →
        968*(m:ℝ)^2*densityE x < ((Probe.missing m:ℝ)+21)^2) ∧
      ((∀ x ∈ Icc p (1/2:ℝ), densityE x = 0) ↔
        ∀ d : ℕ, 0 < d → ∃ m ≥ d, d * Probe.missing m < m) := by
  obtain ⟨p,hp,hpos⟩ := least_zero
  have hu := first_strict hp
  have hl := lower_strict hp
  have hh : 11/24 ≤ p := by linarith only [hl]
  exact ⟨density_continuous,fun _ h => periodic_estimates h,
    fun _ h => SpinRise.covered h,fun _ h => KitaevCut.Count.Interval98.zero h.1 h.2,
    window_zero,gap_and_doublet,p,hp,hl,hu,hu.trans (by norm_num),hu.trans (by norm_num),
    hpos,fun _ h => finite_pair hp h,fun _ h _ hm => Probe.Mesh.return_bound hp hh hm h,
    Probe.integer_criterion hp hh⟩

end
end Theory.B28
