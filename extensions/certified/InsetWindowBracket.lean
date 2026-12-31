import RingConsequences
import RiseTotal

/-!
# Both endpoints of the bracket for the least zero
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Inset.WindowCertified
open KitaevLimit Set

theorem bracket :
    ∃ p : ℝ, IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p ∧
      0.460135 < p ∧ p ≤ 100000/212943 ∧ (100000/212943:ℝ) < 0.46961 ∧ p < 0.46961 ∧ p < 0.47 ∧
      ∀ a : ℝ, 0 ≤ a → a < p → 0 < densityE a := by
  obtain ⟨p,hp,ha,hb,hc,hd⟩ := below_046961
  exact ⟨p,hp,SpinRise.covered.zero_gt hp.1.1.1 hp.1.2,ha,by norm_num,
    hc.trans_le (by norm_num),hc.trans_le (by norm_num),hd⟩

open Filter UnsolvedTargets.Kitaev
open scoped Topology

/-- The same two bounds when the first zero is defined using the periodic
ground energies. The finite rings at the first zero have positive and
uniformly bounded energy. -/
theorem ring_bracket :
    ∃ p : ℝ, IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧
        ∃ E : ℕ → ℝ, (∀ n, ground (n+3) α (E n)) ∧
          Tendsto (fun n => E n / ((n+3 : ℕ) : ℝ)) atTop (𝓝 0)} p ∧
      0.460135 < p ∧ p ≤ 100000/212943 ∧ p < 0.46961 ∧ p < 0.47 ∧
      ∀ n E, ground (n+3) p E → 0 < E ∧ E < 0.397169 := by
  obtain ⟨p,hp,hlo,hhi,_,hc,hd,_⟩ := bracket
  refine ⟨p, ⟨⟨hp.1.1,(ring_zero_iff hp.1.1).mp hp.1.2⟩,?_⟩,
    hlo,hhi,hc,hd, fun n _ => least_ring_energy hp n⟩
  intro a h
  exact hp.2 ⟨h.1,(ring_zero_iff h.1).mpr h.2⟩


end Theory.KitaevCut.Inset.WindowCertified
