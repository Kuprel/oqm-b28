import KinkMass

/-!
# A signed-energy obstruction to a second thermodynamic transition
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevCut.Kink
open Matrix Filter Set Join KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i m : ℕ} {t a r s p : ℝ}

open Turn

noncomputable def checkPin : ∀ n, V n → Prop
  | 0, _ => True
  | 1, y => 3 * (y (Sum.inl ()) - y (Sum.inr ()))^2 ≤
      (y (Sum.inl ()) + y (Sum.inr ()))^2
  | n+2, y => checkPin (n+1) (avg (n+1) y) ∧ 0 ≤ pin (high y) (high y)

noncomputable def checkAll : ∀ n, V n → Prop
  | 0, _ => True
  | n+1, u => checkAll n (u ∘ Sum.inl) ∧ checkPin n (u ∘ Sum.inr)

theorem pin_nonneg {y : V n} (h : checkPin n y) : 0 ≤ pin y y := by
  induction n with
  | zero => rw [pin_zero]; exact mul_self_nonneg _
  | succ n ih =>
    cases n with
    | zero =>
      rw [checkPin] at h
      rw [pin_one]
      exact div_nonneg (sub_nonneg.mpr h) (by norm_num)
    | succ n =>
      rw [checkPin] at h
      rw [pin_split]
      exact add_nonneg (mul_nonneg (by norm_num) (ih h.1)) h.2

theorem check_bound {u : V n} (h : checkAll n u) :
    (u (vac n))^2 ≤ base u u := by
  induction n with
  | zero => rw [vac,base_zero,pow_two]
  | succ n ih =>
    rw [checkAll] at h
    rw [base_more]
    exact le_add_of_le_of_nonneg (ih h.1) (pin_nonneg h.2)

theorem sign {u : V n} (ht : 0 < t) (hu : Good (D t n) u 0) (h : checkAll n u) :
    0 < u ⬝ᵥ (direction n *ᵥ u) := by
  apply pos_of_mul_pos_right _ ht.le
  rw [root ht hu,← split]
  exact lt_of_lt_of_le (pow_pos (hu.pos (site ht n).neg (site ht n).conn (vac n)) 2)
    (check_bound h)

def obstruction (n : ℕ) : Prop :=
  ∃ t ∈ Ioo (firstRoot n) (lastRoot n), 0 < t ∧ ∃ u, Good (D t n) u 0 ∧
    core u + blocks distant n u ≤ 3 * blocks adjacent n u ∧ ¬ checkAll n u

variable (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
include hp

theorem necessary (hfail : ¬ ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0) :
    ∀ᶠ n in atTop, obstruction n := by
  obtain ⟨k,z,h⟩ := not_not.mp (mt (single_iff_no_chain hp).mpr hfail)
  filter_upwards [eventually_ge_atTop k] with n hn
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨u,hu,hl⟩ := (h.falls j).nonpositive
  have ht := (h.falls j).pos
  refine ⟨_,h.inside j,ht,u,hu,?_,fun ok => hl.not_gt (sign ht hu ok)⟩
  have hz := mul_nonpos_of_nonneg_of_nonpos ht.le hl
  rw [root ht hu] at hz
  linarith

theorem single (h : ∃ᶠ n in atTop, ∀ t ∈ Ioo (firstRoot n) (lastRoot n),
    0 < t → ∀ u, Good (D t n) u 0 → checkAll n u) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  by_contra fail
  obtain ⟨_,ok,t,hi,ht,u,hu,-,no⟩ := (h.and_eventually (necessary hp fail)).exists
  exact no (ok t hi ht u hu)

theorem single_total (h : ∃ᶠ n in atTop, ∀ t ∈ Ioo (firstRoot n) (lastRoot n),
    0 < t → ∀ u, Good (D t n) u 0 →
      3 * blocks adjacent n u < core u + blocks distant n u) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  by_contra fail
  obtain ⟨_,ok,t,hi,ht,u,hu,low,-⟩ := (h.and_eventually (necessary hp fail)).exists
  exact low.not_gt (ok t hi ht u hu)

end
end Theory.KitaevCut.Kink
