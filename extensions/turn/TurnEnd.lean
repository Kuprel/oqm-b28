import TurnRare

/-!
# The increasing roots converge to the other end of a zero interval
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Turn
open Matrix Filter Set KitaevLimit Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q₀ K x y z ε α β : ℝ}

variable {z₀ : ℕ → ℝ}
variable (h : Chain N lastLimit z₀)
include h

theorem Chain.upper_zero (hr : ∀ j, z₀ j < r) (hrb : r ≤ lastLimit) : bulk r = 0 := by
  have hp := (h.root 0).1.trans (hr 0)
  have h1 : r < 1 := hrb.trans_lt ((lastLimit_lt 0).trans_le
    (root_bounds (lastRoot_greatest 0).1.1 (lastRoot_greatest 0).1.2).2)
  have ha : 1/(2+r) ∈ Icc (0:ℝ) (1/2) :=
    ⟨by positivity,(div_le_iff₀ (by positivity : 0 < 2+r)).mpr (by linarith)⟩
  refine (density_nonneg ha).eq_or_lt.resolve_right ?_ |>.symm
  intro pos
  obtain ⟨j,hj⟩ := eventually_atTop.mp (eventually_not_negative hp h1 pos)
  exact hj (N+j) (Nat.le_add_left _ _) ((h.falls j).right r ⟨hr j,hrb⟩)

theorem Chain.endpoint :
    ∃ x ∈ Ioc rootLimit lastLimit, Transition x ∧ Tendsto z₀ atTop (𝓝 x) ∧
      (∀ j, z₀ j < x) ∧ ∀ r ∈ Icc x lastLimit, bulk r = 0 := by
  obtain ⟨r,hr,tr,hz,top⟩ := h.limit
  exact ⟨r,⟨(top 0).1.trans (top 0).2,hr⟩,tr,hz,fun j => (top j).2,
    fun _ he => h.upper_zero (fun j => (top j).2.trans_le he.1) he.2⟩

theorem Chain.failure
    (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p) :
    ¬ ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  intro hs
  have hl := (single_iff_limits hp).mp hs
  exact ((rootLimit_lt (N+0)).trans ((h.inside 0).1.trans (h.falls 0).lt)).ne hl

omit h in
theorem single_iff_no_chain
    (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p) :
    (∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0) ↔ ¬ ∃ N z, Chain N lastLimit z := by
  refine ⟨fun ok ⟨_,_,g⟩ => g.failure hp ok,fun hn => (single_iff_limits hp).mpr ?_⟩
  by_contra hne
  obtain ⟨k,hk⟩ := exists_chain (rootLimit_le_lastLimit.lt_of_ne hne)
  exact hn ⟨k,_,hk⟩

end
end Theory.KitaevCut.Turn
