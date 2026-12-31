import PathGapSignal

/-!
# A widest open interval of positive density between zeros

The limiting width is attained. If it is positive, its endpoints
give an interval of positive density strictly above the first zero.
-/

set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace Theory.KitaevPauli.Ring.PathGap
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Real
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l rN : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

open Filter

theorem width_attained {S : Set ℝ} (hc : IsCompact S) (hn : S.Nonempty)
    (hs : S ⊆ Icc (0:ℝ) (1/2)) : ∃ a b, Hole S a b ∧ width S = b-a := by
  let ok := {q : ℝ × ℝ | q.1 ≤ q.2} ∩
    (⋂ x ∈ S, {q : ℝ × ℝ | x ≤ q.1} ∪ {q : ℝ × ℝ | q.2 ≤ x})
  have hok : IsClosed ok :=
    (isClosed_le continuous_fst continuous_snd).inter
      (isClosed_iInter fun _ => isClosed_iInter fun _ =>
        (isClosed_le continuous_const continuous_fst).union (isClosed_le continuous_snd continuous_const))
  let A := (S ×ˢ S) ∩ ok
  have iff (a b : ℝ) : (a,b) ∈ A ↔ Hole S a b := by
    constructor
    · exact fun h => ⟨h.1.1,h.1.2,h.2.1,mem_iInter₂.mp h.2.2⟩
    intro h
    exact ⟨⟨h.1,h.2.1⟩,h.2.2.1,mem_iInter₂.mpr h.2.2.2⟩
  obtain ⟨x,hx⟩ := hn
  have na : A.Nonempty := ⟨(x,x),(iff _ _).mpr ⟨hx,hx,le_rfl,fun _ _ => le_total _ _⟩⟩
  obtain ⟨⟨a,b⟩,hab,hm⟩ := ((hc.prod hc).inter_right hok).exists_isMaxOn na
    (continuous_snd.sub continuous_fst).continuousOn
  have h := (iff _ _).mp hab
  refine ⟨a,b,h,le_antisymm (csSup_le ⟨0,zero_size ⟨x,hx⟩⟩ ?_) (h.le_width hs)⟩
  rintro w ⟨i,j,hij,rfl⟩
  exact hm ((iff _ _).mpr hij)

theorem Hole.positive_inside (h : Hole zeros a b) (hx : x ∈ Ioo a b) : 0 < densityE x := by
  have hi : x ∈ Icc (0:ℝ) (1/2) :=
    ⟨(zeros_domain h.1).1.trans hx.1.le,hx.2.le.trans (zeros_domain h.2.1).2⟩
  apply (density_nonneg hi).lt_of_ne
  intro he
  exact (h.2.2.2 x ⟨hi,he.symm⟩).elim hx.1.not_ge hx.2.not_ge

theorem widest_positive (hw : 0 < width zeros) :
    ∃ a b, a ∈ zeros ∧ b ∈ zeros ∧ a < b ∧ b-a = width zeros ∧
      ∀ x ∈ Ioo a b, 0 < densityE x := by
  obtain ⟨a,b,h,hh⟩ := width_attained zeros_compact ⟨_,zeros_half⟩ zeros_domain
  exact ⟨a,b,h.1,h.2.1,by linarith,hh.symm,fun _ hx => h.positive_inside hx⟩

theorem length_bound (ha : a ∈ zeros) (hb : b ∈ zeros)
    (hx : ∀ x ∈ Ioo a b, 0 < densityE x) : b-a ≤ width zeros := by
  by_cases he : a ≤ b
  · have h : Hole zeros a b := by
      refine ⟨ha,hb,he,?_⟩
      intro x h
      by_contra! hn
      exact (hx x hn).ne h.2.symm
    exact h.le_width zeros_domain
  exact (sub_nonpos.mpr (le_of_not_ge he)).trans (width_nonneg ⟨_,zeros_half⟩ zeros_domain)

theorem interval_iff_limit (hp : FirstZero p) :
    Interval p ↔ Tendsto (fun n => (largest n:ℝ)/(4 * (steps n:ℝ))) atTop (nhds 0) := by
  rw [← hp.width_iff]
  exact ⟨fun h => h ▸ width_limit,fun h => tendsto_nhds_unique width_limit h⟩

end
end Theory.KitaevPauli.Ring.PathGap
