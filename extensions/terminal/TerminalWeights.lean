import TerminalTurn

/-!
# Positive weights with geometric mean at least one
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevPauli.Ring.Terminal
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

def Good (u : Config n → ℝ) : Prop :=
  (∀ w, 0 < u w) ∧ 0 ≤ ∑ w, Real.log (u w)

theorem good_one (n : ℕ) : Good (fun _ : Config n => (1:ℝ)) := by simp [Good]

theorem Good.total {u : Config n → ℝ} (h : Good u) :
    (Fintype.card (Config n):ℝ) ≤ ∑ w, u w := by
  have s := Finset.sum_le_sum (s := Finset.univ) (fun i _ => Real.log_le_sub_one_of_pos (h.1 i))
  rw [Finset.sum_sub_distrib] at s
  simpa using sub_nonneg.mp (h.2.trans s)

theorem Good.plain {u : Config n → ℝ} (h : Good u) (i : Fin (n+3)) :
    Good (plain i u) := by
  refine ⟨fun w => ?_,?_⟩
  · unfold Terminal.plain
    split <;> exact h.1 _
  let f (w : Config n) := if w.1 i = 0 then Real.log (u w) else 0
  have e (w : Config n) :
      Real.log (Terminal.plain i u w) - Real.log (u w) = f (turn i w) - f w := by
    simp only [Terminal.plain,f,turn_same]
    split <;> simp
  have z := Finset.sum_congr (s₂ := Finset.univ) rfl (fun w _ => e w)
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,turn_sum,sub_self,sub_eq_zero] at z
  exact z.ge.trans' h.2

theorem Good.stamp_pos {u : Config n → ℝ} (h : Good u) (i : Fin (n+3)) (w : Config n) :
    0 < stamp i u w := by
  have hu := h.1 w
  have hv := h.1 (turn i w)
  unfold stamp
  split <;> positivity

theorem pair_log {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log x + Real.log y + 2*Real.log 3 ≤
    Real.log (x+x+y) + Real.log (y+y+x) := by
  rw [← Real.log_mul hx.ne' hy.ne',← Real.log_mul (by positivity) (by positivity),
    show 2*Real.log 3 = Real.log (3^2) by rw [Real.log_pow];norm_num,
    ← Real.log_mul (by positivity) (by norm_num)]
  apply Real.log_le_log (by positivity)
  nlinarith only [sq_nonneg (x-y)]

theorem Good.gain {u : Config n → ℝ} (h : Good u) (i : Fin (n+3)) :
    (∑ _ : Config n, Real.log 3) ≤ 2 * ∑ w, Real.log (stamp i u w) := by
  have pair (w : Config n) : Real.log (u w) + Real.log (u (turn i w)) +
      (if w.1 i = 0 then 0 else 2*Real.log 3) ≤
      Real.log (stamp i u w) + Real.log (stamp i u (turn i w)) := by
    simp only [stamp,turn_same,turn_twice]
    split
    · rw [add_zero,add_comm]
    exact pair_log (h.1 w) (h.1 _)
  have e := Finset.sum_le_sum (s := Finset.univ) fun w _ => pair w
  simp only [Finset.sum_add_distrib,balanced] at e
  rw [turn_sum i (fun w => Real.log (u w)),turn_sum i (fun w => Real.log (stamp i u w))] at e
  linarith only [e,h.2]

end
end Theory.KitaevPauli.Ring.Terminal
