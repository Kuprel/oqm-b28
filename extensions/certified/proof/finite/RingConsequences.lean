import InsetWaveResult
import Kitaev.Cut.Extremes
import CutShort

/-!
# Total energy on every periodic ring at the certified coupling

For an interior zero the energy on a finite periodic ring remains strictly
positive. A uniform ceiling for all those energies gives an explicit rate
for convergence of the energy per site to zero.
-/
set_option autoImplicit false
namespace Theory.KitaevCut.Inset.WindowCertified
open Set KitaevLimit UnsolvedTargets.Kitaev

theorem ring_energy (n : ℕ) {E : ℝ} (hE : ground (n+3) (100000/212943) E) :
    0 < E ∧ E < 0.397169 :=
  Reflection.ceiling (by norm_num) le_rfl density_zero hE

theorem energy_per_site (n : ℕ) {E : ℝ} (hE : ground (n+3) (100000/212943) E) :
    0 < E / ((n+3 : ℕ) : ℝ) ∧ E / ((n+3 : ℕ) : ℝ) < 0.397169 / ((n+3 : ℕ) : ℝ) := by
  obtain ⟨hp,hb⟩ := ring_energy n hE
  exact ⟨div_pos hp (by positivity), div_lt_div_of_pos_right hb (by positivity)⟩

theorem energy_from_503 (N : ℕ) [NeZero N] (hN : 503 ≤ N) {E : ℝ}
    (hE : ground N (100000/212943) E) :
    0 < E ∧ E < 0.397169 ∧ E / N < 0.00079 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 3 ≤ N)
  obtain ⟨hp,hb⟩ := ring_energy n hE
  refine ⟨hp, hb, (div_lt_iff₀ (by positivity : 0 < ((n+3 : ℕ) : ℝ))).mpr ?_⟩
  have h : (503 : ℝ) ≤ ((n+3 : ℕ) : ℝ) := by exact_mod_cast hN
  linarith

theorem least_ring_energy {p : ℝ}
    (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p) (n : ℕ)
    {E : ℝ} (hE : ground (n+3) p E) : 0 < E ∧ E < 0.397169 := by
  have hpos : 0 < p := by
    have h := hp.1.1.1
    apply lt_of_le_of_ne h
    intro h0
    have hz := hp.1.2
    rw [← h0] at hz
    rw [density_origin] at hz
    norm_num at hz
  exact Reflection.ceiling hpos (first_zero_bound hp).1 hp.1.2 hE

end Theory.KitaevCut.Inset.WindowCertified

