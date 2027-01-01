import MovingRatio

/-!
# Every interior fraction occurs at a unique positive radius
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Moving
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding PairDecay Saddle Band
open scoped Real
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y w d M θ : ℝ} {l : ℕ}
variable {T : ℕ → ℝ} {L : ℕ → ℕ}

theorem low_end (hn : 0 < n) (hx : 0 < x) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ density n t < x := by
  have hm := marks_pos hn one_pos (mode_good one_pos n)
  obtain ⟨t,ht,ht'⟩ := exists_between (lt_min one_pos (div_pos hx hm))
  have h1 := (lt_min_iff.mp ht').1
  have h2 := (lt_div_iff₀ hm).mp (lt_min_iff.mp ht').2
  have h3 := marks_order h1 ht (mode_good ht n) (mode_good one_pos n)
  refine ⟨t,ht,h1,?_⟩
  have he := (mul_le_mul_of_nonneg_left h3 ht.le).trans_lt h2
  have hg : 1 ≤ growth n t := by
    rw [← hit ht (mode_good ht n)]
    exact (mass_ge (mode_good ht n)).trans
      (le_add_of_nonneg_right (mul_pos ht (marks_pos hn ht (mode_good ht n))).le)
  rw [density_eq,div_lt_iff₀ (growth_pos ht n)]
  exact he.trans_le (le_mul_of_one_le_right hx.le hg)

theorem high_end (hn : 0 < n) (hx : x < 1) :
    ∃ t : ℝ, 1 < t ∧ x < density n t := by
  have hu := mode_good one_pos n
  have hm := marks_pos hn one_pos hu
  have hd := mul_pos (sub_pos.mpr hx) hm
  obtain ⟨t,ht⟩ := exists_gt (max 1 (Crowding.mass (mode n 1) / ((1-x)*marks (mode n 1))))
  obtain ⟨h1,h2⟩ := max_lt_iff.mp ht
  have ht' := one_pos.trans h1
  have hv := mode_good ht' n
  have h3 := (div_lt_iff₀ hd).mp h2
  have hw : Crowding.mass (mode n t) ≤ Crowding.mass (mode n 1) := by
    have hg := support one_pos hv.unit
    rw [← hit one_pos hu] at hg
    linarith only [hg,marks_order h1 one_pos hu hv]
  have ha : Crowding.mass (mode n t) < (1-x)*growth n t := by
    have hb : t * marks (mode n 1) ≤ growth n t := by
      linarith only [support ht' hu.unit,mass_ge hu]
    apply hw.trans_lt
    exact h3.trans_le (by rw [← mul_assoc,mul_comm t,mul_assoc]
                          exact mul_le_mul_of_nonneg_left hb (sub_pos.mpr hx).le)
  refine ⟨t,h1,?_⟩
  rw [density_eq,lt_div_iff₀ (growth_pos ht' n)]
  linarith only [ha,hit ht' hv]

theorem attain (hn : 0 < n) (hx : x ∈ Ioo (0:ℝ) 1) :
    ∃ t : ℝ, 0 < t ∧ density n t = x := by
  obtain ⟨l,hl,hl',hlx⟩ := low_end hn hx.1
  obtain ⟨r,hr,hrx⟩ := high_end hn hx.2
  have hc : ContinuousOn (density n) (Icc l r) :=
    fun _ hu => (density_cont hn (hl.trans_le hu.1)).continuousWithinAt
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (hl'.trans hr).le hc
    (show x ∈ Icc (density n l) (density n r) from ⟨hlx.le,hrx.le⟩)
  exact ⟨t,hl.trans_le ht.1,he⟩

theorem reflects (hn : 0 < n) (hp : 0 < p) (hq : 0 < q) :
    density n p < density n q ↔ p < q := by
  refine ⟨fun h => ?_,density_increases hn hp⟩
  rcases lt_trichotomy p q with he|he|he
  · exact he
  · subst p; exact (lt_irrefl _ h).elim
  · exact (not_lt.mpr (density_increases hn hq he).le h).elim

end
end Theory.KitaevCut.Moving
