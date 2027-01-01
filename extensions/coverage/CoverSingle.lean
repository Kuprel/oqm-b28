import CoverOrders

/-!
# Collecting the contributions from every starting site
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Cover
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Odds
open scoped Real
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y w d M θ : ℝ} {l : ℕ}

theorem collect (v : Vec n) (h : ∀ j < n, p ≤ (flipAt n j *ᵥ v) (vac n)) :
    n*p ≤ singleSum v := by
  induction n with
  | zero => change (↑(0:ℕ):ℝ)*p ≤ 0; simp
  | succ n ih =>
    have ha := h 0 (Nat.succ_pos n)
    rw [flip_ends] at ha
    have hg : ∀ j < n, p ≤ (flipAt n j *ᵥ kept v) (vac n) := by
      intro j hj
      rw [← flip_skip]
      exact h _ (Nat.succ_lt_succ hj)
    rw [single_step,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add (ih _ hg) ha

theorem singles (n k i : ℕ) :
    ((n:ℝ)+1)*((fraction n)^k*(part (n+1) k i (vac (n+1)))) ≤
      singleSum (part (n+1) k i) := by
  rw [← Nat.cast_succ]
  apply collect
  intro j hj
  have h := shifted n k i j (Nat.le_of_lt_succ hj) _ (empty_cone _)
  rwa [atZero_dot,atZero_dot] at h

theorem positive_home (hn : 0 < n) (h : i ≤ k) : 0 < part n k i (vac n) := by
  induction k generalizing i with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero h
    rw [part_start]
    exact zero_lt_one
  | succ k ih =>
    cases i with
    | zero =>
      rw [part_null,idle,real_natural,add_mulVec,one_mulVec,Pi.add_apply]
      refine add_pos_of_pos_of_nonneg (ih (Nat.zero_le _)) ?_
      exact (total n).1.ok.pos.vector (part_cone n k 0).1 _
    | succ i =>
      rw [part_next,Pi.add_apply]
      apply add_pos_of_nonneg_of_pos ((part_cone n k (i+1)).stay.1 _)
      have hl := (total n).2.low (empty_cone _) (part_cone n k i)
      rw [atZero_dot,atZero_dot] at hl
      have ht := ih (Nat.le_of_succ_le_succ h)
      exact lt_of_lt_of_le (by positivity) hl

end
end Theory.KitaevCut.Cover
