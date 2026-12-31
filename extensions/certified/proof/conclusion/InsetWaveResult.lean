import InsetWaveEndpoints

/-!
# An all-length Lean upper bound strictly below 0.46961

All finite computations enter through checked theorems. The density
identity is at a single explicit coupling. The least zero bound uses
compactness and does not require connectedness of the zero set.
-/
set_option autoImplicit false
namespace Theory.KitaevCut.Inset.WindowCertified
open Set Machine Machine.Iron KitaevLimit Galerkin
noncomputable section

theorem solution : HasSolution (12943/100000) :=
  Rotor.realization.solution

theorem density_zero : densityE (100000/212943) = 0 :=
  Rotor.realization.zero

theorem zero_energy : bulk (12943/100000) = 0 :=
  Rotor.realization.bulk_zero

theorem all_lengths (n : ℕ) :
    NegativeAt (12943/100000) n ∧ (D (12943/100000) n).det ≠ 0 :=
  Rotor.realization.cuts n

theorem from_503_sites (n : ℕ) (_ : 502 ≤ n) :
    NegativeAt (12943/100000) n ∧ (D (12943/100000) n).det ≠ 0 :=
  all_lengths n

theorem root_bounds (n : ℕ) :
    12943/100000 ≤ lastLimit ∧ 12943/100000 < lastRoot n :=
  Rotor.realization.largest n

theorem first_zero_bound {p : ℝ}
    (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p) :
    p ≤ 100000/212943 ∧ p < 46961/100000 :=
  Rotor.realization.bound hp

theorem below_046961 :
    ∃ p : ℝ, IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p ∧
      p ≤ 100000/212943 ∧ (100000/212943:ℝ) < 46961/100000 ∧ p < 46961/100000 ∧
      ∀ a : ℝ, 0 ≤ a → a < p → 0 < densityE a := by
  obtain ⟨p,hp,h⟩ := KitaevLimit.least_zero
  obtain ⟨hb,hl⟩ := first_zero_bound hp
  exact ⟨p,hp,hb,by norm_num,hl,h⟩

open Filter UnsolvedTargets.Kitaev
open scoped Topology

/-- The limit concerns the ground energy of the periodic Majorana Hamiltonian
on every ring of size at least three. -/
theorem ring_at_point (E : ℕ → ℝ)
    (hE : ∀ n, ground (n+3) (100000/212943) (E n)) :
    Tendsto (fun n => E n / ((n+3 : ℕ) : ℝ)) atTop (𝓝 0) := by
  simpa only [density_zero] using ground_limit (by norm_num) hE

theorem ring_zero_iff {α : ℝ} (ha : α ∈ Icc 0 (1/2 : ℝ)) :
    densityE α = 0 ↔ ∃ E : ℕ → ℝ, (∀ n, ground (n+3) α (E n)) ∧
      Tendsto (fun n => E n / ((n+3 : ℕ) : ℝ)) atTop (𝓝 0) := by
  constructor
  · intro h
    exact ⟨ringE α,ring_ground α,by simpa only [h] using ring_limit ha⟩
  · rintro ⟨E,hE,he⟩
    exact tendsto_nhds_unique (ground_limit ha hE) he

/-- The quantitative target in B28, with the zero set written directly in
terms of the periodic ground energies. No assumption about connectedness
or a transition point appears in the hypotheses. -/
theorem b28_quantitative :
    ∃ p : ℝ, IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧
        ∃ E : ℕ → ℝ, (∀ n, ground (n+3) α (E n)) ∧
          Tendsto (fun n => E n / ((n+3 : ℕ) : ℝ)) atTop (𝓝 0)} p ∧
      p ≤ 100000/212943 ∧ p < 0.46961 ∧ p < 0.47 := by
  obtain ⟨p,hp,ha,_,hc,_⟩ := below_046961
  refine ⟨p,⟨⟨hp.1.1,(ring_zero_iff hp.1.1).mp hp.1.2⟩,?_⟩,
    ha,hc.trans_le (by norm_num),hc.trans_le (by norm_num)⟩
  intro a h
  exact hp.2 ⟨h.1,(ring_zero_iff h.1).mpr h.2⟩


end
end Theory.KitaevCut.Inset.WindowCertified
