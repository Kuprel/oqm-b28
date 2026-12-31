import InsetOpen43
import RiseTotal

/-! # Both inequalities for the least zero of the periodic energy density -/
set_option autoImplicit false
namespace Theory.KitaevCut.Inset.WindowCertified
open Set KitaevLimit Neighborhood UnsolvedTargets.Kitaev Filter Topology

theorem open_bracket :
    ∃ p : ℝ, IsLeast {x : ℝ | x ∈ Icc 0 (1/2 : ℝ) ∧
        ∃ E : ℕ → ℝ, (∀ n, ground (n+3) x (E n)) ∧
          Tendsto (fun n => E n / ((n+3 : ℕ) : ℝ)) atTop (𝓝 0)} p ∧
      0.460135 < p ∧ p < 100000/212943 ∧ p < 0.47 ∧
      (∀ x, 0 ≤ x → x < p → 0 < densityE x) ∧
      ∀ (n : ℕ) [NeZero n], 3 ≤ n → ∀ E, ground n p E → 0 < E ∧ E < 0.3308 := by
  obtain ⟨p,hp,hq,hr⟩ := strict_ring
  obtain ⟨a,ha,hz⟩ := KitaevLimit.least_zero
  obtain rfl := hp.unique (least_ring ha)
  exact ⟨_,hp,SpinRise.covered.zero_gt ha.1.1.1 ha.1.2,hq,
    hq.trans (by norm_num),hz,hr⟩

end Theory.KitaevCut.Inset.WindowCertified
