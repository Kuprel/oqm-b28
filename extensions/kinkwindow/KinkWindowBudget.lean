import KinkWindowCone

/-!
# A telescoping inequality from two boundaries of size three and one interior of size four
-/

set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Theory.KitaevCut.KinkWindow
open Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization ReflectCut
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p : ℝ} {v w u : V n}

abbrev Form := V 3 → V 3 → ℝ

def fee (v : V n) := weight n v - 3 * adjacent n v

def near (v : V n) := core v - 3 * blocks adjacent n v

theorem near_step (x : V (n+1)) : near x = near (lo x) + fee (hi x) := by
  rw [near,core,blocks,blocks,near,core,fee]
  change (lo x (vac n))^2 + (blocks weight n (lo x) + weight n (hi x)) -
    3 * (blocks adjacent n (lo x) + adjacent n (hi x)) = _
  ring

theorem fee_step (x : V (n+2)) : fee x = 2 * fee (avg (n+1) x) := by
  rw [fee,fee,weight,adjacent]
  ring

structure Local (t : ℝ) (Q : Form) : Prop where
  intro3 : ∀ v, Window t v (0 : V 3) → Q v 0 ≤ 0
  step4 : ∀ x y : V 4, Window t x y →
    Q (lo x) (pass t x y) ≤ fee (hi x) + 2 * Q (avg 3 x) (avg 3 y)
  end3 : ∀ v w : V 3, Window t v w → rem t v w = 0 → 0 < near v + Q v w

noncomputable def extend (Q : Form) : ∀ n, V n → V n → ℝ
  | 0, _, _ => 0
  | 1, _, _ => 0
  | 2, _, _ => 0
  | 3, x, y => Q x y
  | n+4, x, y => 2 * extend Q (n+3) (avg (n+3) x) (avg (n+3) y)

variable {Q : Form}

theorem avg_pass (t : ℝ) (x y : V (n+2)) :
    avg n (pass t x y) = pass t (avg (n+1) x) (avg (n+1) y) := by
  rw [pass,avg_add,avg_scale,pass,avg_hi,avg_lo]

theorem Local.beginning (g : Local t Q) (ht : 0 < t) (hn : 3 ≤ n)
    (h : Window t v 0) : extend Q n v 0 ≤ 0 := by
  induction n, hn using Nat.le_induction with
  | base => exact g.intro3 v h
  | succ n hn ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
    have e := h.fold ht
    rw [avg_zero] at e
    rw [extend,avg_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (ih e)

theorem Local.middle {x y : V (n+1)} (g : Local t Q) (ht : 0 < t) (hn : 3 ≤ n)
    (h : Window t x y) :
    extend Q n (lo x) (pass t x y) ≤ fee (hi x) + extend Q (n+1) x y := by
  induction n, hn using Nat.le_induction with
  | base => exact g.step4 x y h
  | succ n hn ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
    have e := ih (h.fold ht)
    rw [avg_lo,avg_hi,← avg_pass] at e
    conv_lhs => rw [extend]
    conv_rhs => rw [extend,fee_step]
    linarith only [e]

theorem Local.ending (g : Local t Q) (ht : 0 < t) (hn : 3 ≤ n)
    (h : Window t v w) (e : rem t v w = 0) :
    0 < near v + extend Q n v w := by
  induction n, hn using Nat.le_induction with
  | base => exact g.end3 v w h e
  | succ n hn ih =>
    have a := ih (h.drop ht) (by rw [left_rem,e];rfl)
    have b := g.middle ht hn h
    rw [near_step]
    linarith

theorem Local.bound (g : Local t Q) (ht : 0 < t) (hn : 3 ≤ n)
    (hu : Good (D t n) u 0) : 3 * blocks adjacent n u < core u := by
  obtain ⟨h,e⟩ := root_window ht hu
  have a := g.beginning ht hn h
  have b := g.ending ht hn h e
  unfold near at b
  linarith

end
end Theory.KitaevCut.KinkWindow
