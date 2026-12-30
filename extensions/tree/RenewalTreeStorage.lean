import RenewalRightGain

/-!
# Finite storage tests for the two gains

Variables here are in unweighted coordinates. The cost of each child
therefore comes with a factor r². In a length-conjugated storage matrix
divide both delayed inputs by r before evaluating the quadratic form.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Tree
open Galerkin
noncomputable section

variable {E : Type} [AddCommGroup E] [Module ℝ E]
variable {u f : Series} {e r d c : ℝ} {j : ℕ}

structure LeftTest (C : Column E f) (e r d : ℝ)
    (S : E → ℝ → ℝ → ℝ → ℝ) : Prop where
  zero : ∀ s, S 0 0 0 s ≤ 0
  clear : ∀ v, 0 ≤ S v 0 0 0
  step : ∀ (v : E) (h k s t z : ℝ),
    (C.read v [] - 2*f []*h)^2 +
      r^2 * (S (C.step false v) 0 (s-t) t +
        S (leftUpdate C e v h k s (s-t)) (s-t) 0 z) -
      S v h k s ≤ d^2*(s-t)^2

structure RightTest (C : Column E f) (e r d : ℝ)
    (S : Bool → E → ℝ → ℝ → ℝ) : Prop where
  zero : ∀ s, S false 0 0 s ≤ 0
  clear : ∀ i v, 0 ≤ S i v 0 0
  step : ∀ (i : Bool) (v : E) (h s t z : ℝ),
    C.read v [] ^ 2 +
      r^2 * (S false (C.step false v - (2*h) • C.b) 0 t +
        S true (rightUpdate C e i v s (s-t)) (s-t) z) -
      S i v h s ≤ d^2*(s-t)^2

theorem no_delay (hu : Short j u) (i : Bool) (w : Word) (hw : depth j < w.length) :
    put i u w = 0 := by
  cases w with
  | nil => rfl
  | cons a w =>
    rw [List.length_cons] at hw
    simp [put,hu w (by omega)]

theorem no_run (hu : Short j u) (w : Word) (hw : depth j < w.length) : leftRun u w = 0 := by
  unfold leftRun run front
  refine (tsum_congr (g := fun _ : ℕ => (0:ℝ)) ?_).trans (by simp)
  intro k
  apply hu
  simp
  omega

theorem read_input (hu : Short j u) (w : Word) :
    leftRun u w - leftRun u (false::w) = u w := by
  rw [strip_left ((hu.weighted 2).decay (by norm_num)) w, add_sub_cancel_right]

theorem LeftTest.gain {C : Column E f} {S : E → ℝ → ℝ → ℝ → ℝ}
    (ht : LeftTest C e r d S) (hd : 0 ≤ d) (hu : Short j u) (hb : AtMost r c u) :
    AtMost r (d*c) (bil e f u) := by
  rw [← left_output C e u]
  let Z : Series := fun w => S (leftState C e u w) (put true u w) (put false u w) (leftRun u w)
  refine bound (Z := Z) (k := depth j) hd hb (ht.zero _) ?_ ?_
  · intro w hw
    simp only [Z,no_delay hu _ w hw,no_run hu w hw]
    exact ht.clear _
  intro w
  have h := ht.step (leftState C e u w) (put true u w) (put false u w)
    (leftRun u w) (leftRun u (false::w)) (leftRun u (true::w))
  rw [read_input hu] at h
  simpa only [Z,leftOut,leftState,put.eq_2,Bool.true_eq_false,Bool.false_eq_true,
    ite_false,ite_true] using h

theorem RightTest.direct {C : Column E f} {S : Bool → E → ℝ → ℝ → ℝ}
    (ht : RightTest C e r d S) (hd : 0 ≤ d) (hu : Short j u) (hb : AtMost r c u) :
    AtMost r (d*c) (rightOut C e u) := by
  let Z : Series := fun w => S (flag w) (rightState C e u w) (put true u w) (leftRun u w)
  refine bound (Z := Z) (k := depth j) hd hb (ht.zero _) ?_ ?_
  · intro w hw
    simp only [Z,no_delay hu _ w hw,no_run hu w hw]
    exact ht.clear _ _
  intro w
  have h := ht.step (flag w) (rightState C e u w) (put true u w)
    (leftRun u w) (leftRun u (false::w)) (leftRun u (true::w))
  rw [read_input hu] at h
  simpa only [Z,rightOut,rightState,flag,put.eq_2,Bool.false_eq_true,ite_false,ite_true] using h

theorem RightTest.gain {C : Column E (reflected f)} {S : Bool → E → ℝ → ℝ → ℝ}
    (ht : RightTest C e r d S) (hd : 0 ≤ d) (hu : Short j u) (h0 : u [] = 0)
    (hb : AtMost r c u) : AtMost r (d*c) (bil e u f) := by
  have h : Short j (reflected u) := fun w hw => hu w.reverse (by simpa using hw)
  have g := ht.direct hd h hb.reflected
  rw [right_output _ _ C h0] at g
  simpa only [reflected_twice] using g.reflected

end
end Theory.KitaevCut.Renewal.Tree
