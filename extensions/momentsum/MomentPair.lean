import MomentInterval

/-!
# Verifying the two interval signs from coefficients and point values
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Theory.KitaevCut.InverseMoment
open Splice Matrix Join Set KitaevLimit
open scoped Topology Real
noncomputable section

variable {m n : ℕ} {e s t r : ℝ}
variable {a b x y z k p : ℝ}

theorem pair (hn : Split (test n)) (hm : Split (test m))
    (hr : 0 < r) (h₁ : evaluate r (test n) < 0) (h₂ : 0 < evaluate r (test m)) :
    Left n r ∧ Right m r := by
  constructor
  · intro x hx
    have hx₀ := lt_of_lt_of_le (by positivity) hx.1
    exact not_le.mp fun ha => h₁.not_ge (split_order hn hx₀ hx.2 ha)
  · intro y hy
    exact split_strict hm hr hy.1 h₂

theorem separated_of_endpoints (hn : Split (test n)) (hm : Split (test m))
    (ha : 0 < a) (h₁ : evaluate b (test n) < 0)
    (h₂ : 0 < evaluate a (test m)) :
    ∀ r ∈ Icc a b, Left n r ∧ Right m r := by
  intro r hr
  apply pair hn hm (ha.trans_le hr.1)
  · exact not_le.mp fun ht => h₁.not_ge (split_order hn (ha.trans_le hr.1) hr.2 ht)
  · exact split_strict hm ha hr.1 h₂

theorem right_above_limit (h : Right m r) : lastLimit < r ∨ lastLimit = 0 := by
  rcases (rootLimit_mem.1.trans rootLimit_le_lastLimit).eq_or_lt with he|he
  · exact .inr he.symm
  left
  exact not_le.mp fun hn => ((zero_iff he).mp lastLimit_zero m).not_ge
    (h _ ⟨hn,last_lt_one.le⟩).le

theorem below_limit (ht : 0 < t) (ht' : t ≤ lastLimit)
    (h : ∃ (m : ℕ) (r : ℝ), Left n r ∧ Right m r) :
    evaluate t (test n) < 0 := by
  obtain ⟨m,r,hl,hr⟩ := h
  have hh := (right_above_limit hr).resolve_right (ht.trans_le ht').ne'
  exact not_le.mp fun hn => (hl _ ⟨hit_away ht (ht'.trans last_lt_one.le) hn,
    ht'.trans hh.le⟩).not_ge hn

end
end Theory.KitaevCut.InverseMoment
