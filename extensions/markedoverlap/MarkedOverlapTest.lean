import MarkedOverlapTail

/-!
# A test for a single transition using the occupied branches
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.MarkedOverlap
open ReflectCut OneField Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p : ℝ} {u v : V n}
open BondMoment

open Turn

theorem deficit (ht : 0 < t) (hu : Good (D t n) u 0)
    (hl : u ⬝ᵥ (direction n *ᵥ u) ≤ 0) :
    2 * totalMark u ≤ -BondMoment.slope u 0 ∧ totalMark u < 0 ∧ ¬ control n u ∧
    ∃ i < n, 0 < i ∧ mark n u i < 0 ∧
      2 * n * mark n u i ≤ -BondMoment.slope u 0 := by
  have hz := mul_nonpos_of_nonneg_of_nonpos ht.le hl
  rw [value ht hu] at hz
  have hs : 0 < BondMoment.slope u 0 := OneField.first_pos ht hu
  have hh : 2 * totalMark u ≤ -BondMoment.slope u 0 := by linarith only [hz]
  have he : totalMark u < 0 := by linarith only [hz,hs]
  refine ⟨hh,he,fun hc => he.not_ge (sum_nonnegative (fun _ => mark_nonnegative hc)),?_⟩
  cases n with
  | zero => simp [totalMark] at he
  | succ n =>
    obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image (Finset.range (n+1)) (mark (n+1) u)
      ⟨0,Finset.mem_range.mpr (Nat.succ_pos _)⟩
    have ha : ↑(n+1 : ℕ) * mark (n+1) u i ≤ totalMark u := by
      simpa only [totalMark,Finset.sum_const,Finset.card_range,nsmul_eq_mul] using
        (Finset.sum_le_sum hmin)
    have hi' : mark (n+1) u i < 0 := by
      by_contra! h
      exact he.not_ge ((mul_nonneg (Nat.cast_nonneg _) h).trans ha)
    refine ⟨i,Finset.mem_range.mp hi,?_,hi',?_⟩
    · by_contra! h
      have : i = 0 := by omega
      subst i
      exact hi'.not_ge (mark_first (hu.pos (site ht _).neg (site ht _).conn)).le
    · rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 2)).trans hh

def failure (n : ℕ) : Prop :=
  ∃ t ∈ Ioo (firstRoot n) (lastRoot n), 0 < t ∧ ∃ u, Good (D t n) u 0 ∧
    2 * totalMark u ≤ -BondMoment.slope u 0 ∧ totalMark u < 0 ∧ ¬ control n u ∧
    ∃ i < n, 0 < i ∧ mark n u i < 0 ∧
      2 * n * mark n u i ≤ -BondMoment.slope u 0

variable (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
include hp

theorem necessary (hfail : ¬ ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0) :
    ∀ᶠ n in atTop, failure n := by
  obtain ⟨k,z,h⟩ := not_not.mp (mt (single_iff_no_chain hp).mpr hfail)
  filter_upwards [eventually_ge_atTop k] with n hn
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨u,hu,hl⟩ := (h.falls j).nonpositive
  have ht := (h.falls j).pos
  exact ⟨_,h.inside j,ht,u,hu,deficit ht hu hl⟩

theorem single (h : ∃ᶠ n in atTop, ∀ t ∈ Ioo (firstRoot n) (lastRoot n),
    0 < t → ∀ u, Good (D t n) u 0 →
      -BondMoment.slope u 0 < 2 * totalMark u) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  by_contra fail
  obtain ⟨_,ok,t,hi,ht,u,hu,b,-⟩ := (h.and_eventually (necessary hp fail)).exists
  exact b.not_gt (ok t hi ht u hu)

theorem single_total (h : ∃ᶠ n in atTop, ∀ t ∈ Ioo (firstRoot n) (lastRoot n),
    0 < t → ∀ u, Good (D t n) u 0 → 0 ≤ totalMark u) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  by_contra fail
  obtain ⟨_,ok,t,hi,ht,u,hu,-,b,-⟩ := (h.and_eventually (necessary hp fail)).exists
  exact b.not_ge (ok t hi ht u hu)

theorem single_sites (h : ∃ᶠ n in atTop, ∀ t ∈ Ioo (firstRoot n) (lastRoot n),
    0 < t → ∀ u, Good (D t n) u 0 → ∀ i < n, 0 < i → 0 ≤ mark n u i) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  by_contra fail
  obtain ⟨_,ok,t,hi,ht,u,hu,-,-,-,i,hit,hp',b,-⟩ := (h.and_eventually (necessary hp fail)).exists
  exact b.not_ge (ok t hi ht u hu i hit hp')

theorem single_suffix (h : ∃ᶠ n in atTop, ∀ t ∈ Ioo (firstRoot n) (lastRoot n),
    0 < t → ∀ u, Good (D t n) u 0 → control n u) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  by_contra fail
  obtain ⟨_,ok,t,hi,ht,u,hu,-,-,b,-⟩ := (h.and_eventually (necessary hp fail)).exists
  exact b (ok t hi ht u hu)

end
end Theory.KitaevCut.MarkedOverlap
