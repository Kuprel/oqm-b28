import DualLocal

/-! Convert the boundary estimate to a matrix test on three bits. -/
set_option autoImplicit false
namespace Theory.KitaevCut.Window.Dual
open Finset _root_.Theory.KitaevCut.Window.Field
noncomputable section

variable {n c : ℕ}

theorem localK_mid {u x v : ℕ} (hu : u < 2^c) (hx : x < 2^2) (K : Mat) (φ : ℕ → ℝ) :
    localK c K φ (u+2^c*(x+2^2*v)) =
      ∑ y ∈ range (2^2), K x y * φ (u+2^c*(y+2^2*v)) := by
  rw [localK_apply, (low_div hu).2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  conv_rhs => rw [← flip_sum hx]
  refine sum_congr rfl fun t ht => ?_
  rw [xor_mid hu hx (mem_range.1 ht), Nat.xor_comm x t]

theorem localK_win {u x v : ℕ} (hu : u < 2^c) (hx : x < 2^3) (K : Mat) (φ : ℕ → ℝ) :
    localK (c+1) K φ (u+2^c*(x+2^3*v)) =
      ∑ y ∈ range (2^3), lft K x y * φ (u+2^c*(y+2^3*v)) := by
  have ha : u+2^c*(x%2) < 2^(c+1) := by
    rw [pow_succ]
    have : 2^c*(x%2) ≤ 2^c*1 := Nat.mul_le_mul_left _ (by omega)
    omega
  have aa : u+2^c*(x+2^3*v) = u+2^c*(x%2)+2^(c+1)*(x/2+2^2*v) := by
    rw [pow_succ]
    have e : x = x%2 + 2*(x/2) := (Nat.mod_add_div _ _).symm
    conv_lhs => rw [e]
    ring
  rw [aa, localK_mid ha (show x/2 < 2^2 by omega)]
  conv_rhs => rw [show 2^3 = 2^2*2 by decide, split_low]
  rw [sum_comm (s := range 2)]
  refine sum_congr rfl fun y _ => ?_
  have e : ∀ b ∈ range 2, lft K x (b+2*y) = if x%2 = b then K (x/2) y else 0 := by
    intro b hb
    have hb := mem_range.1 hb
    rw [lft, show (b+2*y)%2 = b by omega, show (b+2*y)/2 = y by omega]
  rw [sum_congr rfl (fun b hb => by rw [e b hb])]
  simp only [ite_mul, zero_mul, sum_ite_eq, mem_range, Nat.mod_lt x (show 0 < 2 by decide), ite_true]
  rw [pow_succ]
  ring_nf

def linL (K : Mat) : Mat := fun x y => sgnb x 0 * lft K x y
def sqL (K : Mat) : Mat := fun x y =>
  ∑ z ∈ range (2^3), lft K z x * lft K z y

theorem left_win {g : ℝ} (hc : c+3 ≤ n) {K : Mat} (s : Twist K) (φ : ℕ → ℝ) :
    2 * Q n c 3 (linL K) φ - Q n c 3 (sqL K) φ ≤
      ∑ x ∈ range (2^n), φ x^2 + ∑ k ∈ range (c+1), hh g n k φ := by
  have b := bound_left (g := g) (show c+1 < n by omega)
    (localK_adj (show c+1+2 ≤ n by omega) K)
    (fun i hi => localK_Lo _ _ (by omega)) (fun i hi => localK_Lo _ _ (by omega))
    (fun i hi => localK_Jo _ _ (by omega)) (localK_swap c s) φ
  have q1 : Q n c 3 (linL K) φ = ∑ x ∈ range (2^n), sl x (c+1) * φ x * localK (c+1) K φ x := by
    rw [split3 hc, Q]
    refine sum_congr rfl fun u hu => sum_congr rfl fun v _ => sum_congr rfl fun x hx => ?_
    have hu := mem_range.1 hu
    have hx := mem_range.1 hx
    have e := bit_mid (v := v) hu hx (show 0 < 3 by norm_num)
    rw [localK_win hu hx, sl, ite_eq_right_of_eq_false _ _ (eq_false (by omega)), sgnb,
      show c+1-1 = c+0 by omega, e, mul_sum]
    exact sum_congr rfl fun y _ => by rw [linL, sgnb]; ring
  have q2 : Q n c 3 (sqL K) φ = ∑ x ∈ range (2^n), (localK (c+1) K φ x)^2 := by
    rw [split3 hc, Q]
    refine sum_congr rfl fun u hu => sum_congr rfl fun v _ => ?_
    symm
    rw [sum_congr rfl fun z hz => by rw [localK_win (mem_range.1 hu) (mem_range.1 hz)]]
    symm
    simp only [sqL, sum_mul]
    rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [pow_two, sum_mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  rw [q1,q2]
  linarith

end
end Theory.KitaevCut.Window.Dual
