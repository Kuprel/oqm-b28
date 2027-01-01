import KinkNextSplit

/-! A potential on two five-bit vectors bounds the signed sum through separation two. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Theory.KitaevCut.KinkNext
open Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization ReflectCut
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p : ℝ} {v w u : V n}
open KinkWindow

abbrev Form6 := V 5 → V 5 → ℝ

structure Window6 (t : ℝ) (Q : Form6) : Prop where
  start : ∀ v, Window t v (0 : V 5) → Q v 0 ≤ 0
  step : ∀ x y : V 6, Window t x y →
    Q (lo x) (pass t x y) ≤ cost _ (hi x) + 2 * Q (avg 5 x) (avg 5 y)
  stop : ∀ v w : V 5, Window t v w → rem t v w = 0 → 0 < short v + Q v w

noncomputable def carry (Q : Form6) : ∀ n, V n → V n → ℝ
  | 0, _, _ => 0
  | 1, _, _ => 0
  | 2, _, _ => 0
  | 3, _, _ => 0
  | 4, _, _ => 0
  | 5, x, y => Q x y
  | n+6, x, y => 2 * carry Q (n+5) (avg (n+5) x) (avg (n+5) y)

variable {Q : Form6}

theorem Window6.beginning (g : Window6 t Q) (ht : 0 < t) (hn : 5 ≤ n)
    (h : Window t v 0) : carry Q n v 0 ≤ 0 := by
  induction n, hn using Nat.le_induction with
  | base => exact g.start v h
  | succ n hn ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
    have e := h.fold ht
    rw [avg_zero] at e
    rw [carry,avg_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (ih e)

theorem Window6.middle {x y : V (n+1)} (g : Window6 t Q) (ht : 0 < t) (hn : 5 ≤ n)
    (h : Window t x y) :
    carry Q n (lo x) (pass t x y) ≤ cost _ (hi x) + carry Q (n+1) x y := by
  induction n, hn using Nat.le_induction with
  | base => exact g.step x y h
  | succ n hn ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
    have e := ih (h.fold ht)
    rw [avg_lo,avg_hi,← avg_pass] at e
    conv_lhs => rw [carry]
    conv_rhs => rw [carry,cost_step]
    linarith only [e]

theorem Window6.ending (g : Window6 t Q) (ht : 0 < t) (hn : 5 ≤ n)
    (h : Window t v w) (e : rem t v w = 0) :
    0 < short v + carry Q n v w := by
  induction n, hn using Nat.le_induction with
  | base => exact g.stop v w h e
  | succ n hn ih =>
    have a := ih (h.drop ht) (by rw [left_rem,e];rfl)
    have b := g.middle ht hn h
    rw [short_step]
    linarith

theorem Window6.bound (g : Window6 t Q) (ht : 0 < t) (hn : 5 ≤ n)
    (hu : Good (D t n) u 0) : 0 < short u := by
  obtain ⟨h,e⟩ := root_window ht hu
  have a := g.beginning ht hn h
  have b := g.ending ht hn h e
  linarith only [a,b]

end
end Theory.KitaevCut.KinkNext
