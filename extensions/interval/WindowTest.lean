import Interval
import FiniteReturn

/-! Narrow the test for a return to positive density. Only roots above
a size-dependent cutoff and below the unresolved upper endpoint matter. -/
set_option autoImplicit false
namespace Theory.KitaevCut.Wide
open Set Filter KitaevLimit
open scoped Topology

noncomputable def cutoff (n : ℕ) := 8/125 + Real.sqrt (1827/409600/((n:ℝ)+1))

variable {α p C : ℝ} {n : ℕ}

/-- Two sufficiently separated roots inside the new window are necessary
for a rise of the indicated height. -/
theorem finite_window (hp : 0.4601 < p) (hz : densityE p = 0)
    (hx : α ∈ Icc p (1/2 : ℝ)) (hc : 2 ≤ C)
    (close : ∀ a b : ℝ, cutoff (n+1) ≤ a → a < b → b < 798/4601 →
      (D a (n+1)).det = 0 → (D b (n+1)).det = 0 →
      Real.sqrt ((n:ℝ)+2) * (b-a) < 2 * (C - Real.sqrt 3)) :
    2 * ((n:ℝ)+2) * densityE α < C^2 * α^2 := by
  have pos : 0 < p := by linarith
  have hi : (1-2*p)/p < 798/4601 := (div_lt_iff₀ pos).mpr (by linarith)
  apply finite_return (n := n) pos hz hx hc
  intro a b c pa ab bd _ ra rb _
  exact close a b (root_window pa ra) ab (bd.trans hi) ra rb

/-- Equivalently, all pairs in the smaller window must cluster on a
subsequence. This statement allows a different subsequence for each tolerance. -/
theorem single_iff_window
    (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (hi : 0.4601 < p) :
    (∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) ↔
      ∀ δ : ℝ, 0 < δ → ∀ N : ℕ, ∃ m ≥ N, ∀ a b : ℝ, cutoff m ≤ a → a < b → b < 798/4601 →
        (D a m).det = 0 → (D b m).det = 0 → b-a < δ := by
  constructor
  · intro all δ pos N
    have small := ((single_iff_width hp).mp all).eventually (Iio_mem_nhds pos)
    obtain ⟨m,hm,w⟩ := ((eventually_ge_atTop N).and small).exists
    refine ⟨m,hm,?_⟩
    intro a b la ab _ ra rb
    have pa : 0 < a := lt_of_lt_of_le (by unfold cutoff; positivity) la
    have lo := (firstRoot_least m).2 ⟨pa,ra⟩
    have up := (lastRoot_greatest m).2 ⟨pa.trans ab,rb⟩
    exact (sub_le_sub up lo).trans_lt w
  intro pairs
  have gt := rootLimit_mem.1.trans rootLimit_le_lastLimit
  rw [first_zero_eq hp, lt_div_iff₀ (by positivity : 0 < 2+lastLimit)] at hi
  have up : lastLimit < 798/4601 := by linarith
  obtain ⟨k,hk⟩ := eventually_atTop.1 (lastRoot_tendsto.eventually (Iio_mem_nhds up))
  apply (single_iff_cluster hp).mpr
  intro δ hd N
  obtain ⟨m,hm,h⟩ := pairs δ hd (max N k)
  obtain ⟨hN,hk'⟩ := max_le_iff.mp hm
  refine ⟨m,hN,?_⟩
  intro a b c pa ab bc ra rb rc
  have bound := (lastRoot_greatest m).2 ⟨(pa.trans ab).trans bc,rc⟩
  exact h _ _ (root_window pa ra) ab (bc.trans (bound.trans_lt (hk m hk'))) ra rb

end Theory.KitaevCut.Wide

#audit_theorem Theory.KitaevCut.Wide.finite_window
#audit_theorem Theory.KitaevCut.Wide.single_iff_window
