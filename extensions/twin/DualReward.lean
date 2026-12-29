import DualWindow

/-! The affine reward from a two-site correction, including the preceding spectator bit. -/
set_option autoImplicit false
namespace Theory.KitaevCut.Window.Dual
open Finset
noncomputable section

def endOp (e : ℝ) (V : Mat) : Mat := fun x y => (1+e) * one x y + V x y

theorem twist_end {V : Mat} (e : ℝ) (h : Twist V) : Twist (endOp e V) := by
  intro i hi j hj
  rw [endOp, endOp, h i hi j hj, one, one]
  have t : (i ^^^ 1 = j ^^^ 1) ↔ j = i := by
    constructor
    · intro a
      have b := congrArg (fun k : ℕ => k ^^^ 1) a.symm
      change (j ^^^ 1) ^^^ 1 = (i ^^^ 1) ^^^ 1 at b
      rwa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at b
    · rintro rfl; rfl
  simp only [t]

def reward (e : ℝ) (V : Mat) : Mat := fun x y =>
  (if x = y then 2*(1+e)*(2 - sgnb x 1 - sgnb x 2) else 0)
    + (sgnb x 0 - (1+e)) * lft V x y + (sgnb y 0 - (1+e)) * lft V y x
    - (if y = x ^^^ (3 <<< 1) then 2*((1+e) - sgnb x 0) else 0) - sqL V x y

theorem reward_mix (V : Mat) (e f t : ℝ) (x y : ℕ) :
    reward ((1-t)*e+t*f) V x y = (1-t)*reward e V x y + t*reward f V x y := by
  unfold reward
  split_ifs <;> ring

def remDiag (e : ℝ) : Mat := fun x y =>
  if x = y then ((1+e)-sgnb x 1)^2 + 2*(1+e)*(1-sgnb x 2) - e^2 - 1 else 0

theorem lft_end (e : ℝ) (V : Mat) (x y : ℕ) :
    lft (endOp e V) x y = (1+e)*one x y + lft V x y := by
  simp only [lft, endOp, one]
  split_ifs <;> first | omega | ring

theorem gram_end (e : ℝ) (V : Mat) {x y : ℕ} (hx : x < 2^3) (hy : y < 2^3) :
    sqL (endOp e V) x y = (1+e)^2*one x y + (1+e)*(lft V x y + lft V y x) + sqL V x y := by
  have times : ∀ z, lft (endOp e V) z x * lft (endOp e V) z y =
      (if z = x then (1+e)^2*one x y + (1+e)*lft V x y else 0) +
      (if z = y then (1+e)*lft V y x else 0) + lft V z x * lft V z y := by
    intro z
    rw [lft_end, lft_end]
    unfold one
    split_ifs <;> subst_vars <;> first | contradiction | ring
  simp only [sqL, times, sum_add_distrib, sum_ite_eq', mem_range, hx, hy, ite_true]
  ring

theorem pieces (e : ℝ) (V : Mat) {x y : ℕ} (hx : x < 2^3) (hy : y < 2^3) :
    reward e V x y =
      linL (endOp e V) x y + linL (endOp e V) y x - sqL (endOp e V) x y +
        bond (1+e) 1 x y + remDiag e x y := by
  rw [reward, linL, linL, lft_end, lft_end, gram_end e V hx hy, bond, remDiag]
  simp only [one, Nat.sub_self]
  by_cases d : x = y
  · subst y
    have u := sgnb_sq x 0
    have v := sgnb_sq x 1
    split_ifs <;> first | contradiction | linear_combination -u - v
  · simp only [ite_eq_right d, ite_eq_right (Ne.symm d)]
    ring

theorem Q_t {n c : ℕ} (M : Mat) (φ : ℕ → ℝ) :
    Q n c 3 (fun x y => M y x) φ = Q n c 3 M φ := by
  unfold Q
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

theorem Q_reward {n c : ℕ} (e : ℝ) (V : Mat) (hc : c+3 ≤ n) (φ : ℕ → ℝ) :
    Q n c 3 (reward e V) φ =
      2*Q n c 3 (linL (endOp e V)) φ - Q n c 3 (sqL (endOp e V)) φ +
        hh (1+e) n (c+1) φ + Q n c 3 (remDiag e) φ := by
  rw [two_mul, ← Q_t (n := n) (c := c) (linL (endOp e V)) φ]
  nth_rw 2 [Q_t]
  rw [hh_eq (by omega) (by omega), ← Q_bond (1+e) hc (by decide : 1 ≤ 1) (by decide),
    ← Q_add, ← Q_sub, ← Q_add, ← Q_add]
  unfold Q
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => sum_congr rfl fun x hx =>
    sum_congr rfl fun y hy => by rw [pieces e V (mem_range.1 hx) (mem_range.1 hy)]

end
end Theory.KitaevCut.Window.Dual
