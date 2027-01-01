import FrontMirrorRoot

/-!
# What a second transition would cost in the interior of every long cut
-/

set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace Theory.KitaevCut.FrontMirror
open ReflectCut Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization Prefix
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p : ℝ}

open Turn

def cost (t : ℝ) (u : V n) := (1+t) * (u ⬝ᵥ (T n *ᵥ u))

theorem equivalence (hn : 0 < n) (ht : 0 < t) {u : V n} (hu : Good (D t n) u 0) :
    0 < u ⬝ᵥ (direction n *ᵥ u) ↔ -cost t u < innerSum t u := by
  have e := root ht hu
  rw [edges hn ht hu] at e
  unfold cost
  have hz : 0 < 1+t := by linarith
  rw [← mul_pos_iff_of_pos_left hz,← e]
  constructor <;> intro h <;> linarith only [h]

theorem negative {x : V n} (h : innerSum t x < 0) :
    ∃ i, 0 < i ∧ i < n ∧ value t x i < 0 := by
  by_contra! hh
  exact h.not_ge (sum_nonneg (fun i hi => hh (i+1) (by omega)
    (by have := mem_range.mp hi; omega)))

def failure (n : ℕ) : Prop :=
  ∃ t ∈ Ioo (firstRoot n) (lastRoot n), 0 < t ∧ ∃ u, Good (D t n) u 0 ∧
    innerSum t u ≤ -cost t u ∧ 0 < cost t u ∧
    ∃ i, 0 < i ∧ i < n ∧ value t u i < 0

variable (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
include hp

theorem necessary (hfail : ¬ ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0) :
    ∀ᶠ n in atTop, failure n := by
  obtain ⟨k,z,h⟩ := not_not.mp (mt (single_iff_no_chain hp).mpr hfail)
  filter_upwards [eventually_ge_atTop k,eventually_gt_atTop 0] with n hn hn'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨u,hu,hl⟩ := (h.falls j).nonpositive
  have ht := (h.falls j).pos
  have e := le_of_not_gt (mt (equivalence hn' ht hu).mpr hl.not_gt)
  have f : 0 < cost _ u := price ht hu
  exact ⟨_,h.inside j,ht,u,hu,e,f,negative (lt_of_le_of_lt e (neg_neg_of_pos f))⟩

theorem single (h : ∃ᶠ n in atTop, ∀ t ∈ Ioo (firstRoot n) (lastRoot n),
    0 < t → ∀ u, Good (D t n) u 0 → -cost t u < innerSum t u) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  by_contra fail
  obtain ⟨_,ok,t,hi,ht,u,hu,b,-⟩ := (h.and_eventually (necessary hp fail)).exists
  exact b.not_gt (ok t hi ht u hu)

theorem single_nonnegative (h : ∃ᶠ n in atTop, ∀ t ∈ Ioo (firstRoot n) (lastRoot n),
    0 < t → ∀ u, Good (D t n) u 0 → ∀ i, 0 < i → i < n → 0 ≤ value t u i) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  by_contra fail
  obtain ⟨_,ok,t,hi,ht,u,hu,_,_,i,ha,hb,hc⟩ := (h.and_eventually (necessary hp fail)).exists
  exact hc.not_ge (ok t hi ht u hu i ha hb)

end
end Theory.KitaevCut.FrontMirror
