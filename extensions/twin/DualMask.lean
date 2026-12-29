import DualCut
import Kitaev.Cut.Noise

/-! A matrix on the last three bits of a prefix, conditioned on an empty run. -/
set_option autoImplicit false
namespace Theory.KitaevCut.Window.Dual
open Finset
noncomputable section

def mask (M : Mat) : Mat := fun x y => if x < 2^3 then (if y < 2^3 then M x y else 0) else 0

def gated (lo r : ℕ) (φ : ℕ → ℝ) (x : ℕ) : ℝ := emp (lo+3) r x * φ x

theorem sum_cut {r : ℕ} (F : ℕ → ℝ) :
    ∑ x ∈ range (2^(r+3)), (if x < 2^3 then F x else 0) = ∑ x ∈ range (2^3), F x := by
  rw [← sum_filter]
  congr 1
  have h : 2^3 ≤ (2:ℕ)^(r+3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  ext i
  simp only [mem_filter, mem_range]
  omega

theorem first {lo r u v x : ℕ} (hu : u < 2^lo) (hx : x < 2^3) :
    emp (lo+3) r (u+2^lo*(x+2^3*v)) = if v%2^r = 0 then 1 else 0 := by
  rw [emp, pow_add 2 lo 3, ← Nat.div_div_eq_div_mul, (low_div hu).2, (low_div hx).2]

theorem Q_mask {n lo r : ℕ} (hn : lo+(r+3) ≤ n) (M : Mat) (φ : ℕ → ℝ) :
    Q n lo (r+3) (mask M) φ = Q n lo 3 M (gated lo r φ) := by
  unfold Q
  refine sum_congr rfl fun u hu => ?_
  have hu := mem_range.1 hu
  have w := Nat.two_pow_pos r
  have z : ∀ v x y, x < 2^3 → y < 2^3 →
      gated lo r φ (u+2^lo*(x+2^3*v)) * gated lo r φ (u+2^lo*(y+2^3*v)) =
        if v%2^r = 0 then φ (u+2^lo*(x+2^3*v)) * φ (u+2^lo*(y+2^3*v)) else 0 := by
    intro v x y hx hy
    rw [gated, gated, first hu hx, first hu hy]
    split <;> ring
  conv_rhs => rw [show n-lo-3 = r+(n-lo-(r+3)) by omega, split_pow]
  have tail0 : ∀ t ∈ range (2^r), t ≠ 0 → ∀ v x y, x < 2^3 → y < 2^3 →
      gated lo r φ (u+2^lo*(x+2^3*(t+2^r*v))) * gated lo r φ (u+2^lo*(y+2^3*(t+2^r*v))) = 0 := by
    intro t ht h v x y hx hy
    rw [z _ _ _ hx hy, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (mem_range.1 ht), ite_eq_right h]
  conv_rhs => rw [sum_eq_single_of_mem 0 (mem_range.mpr w) (fun t ht h => sum_eq_zero fun v _ =>
    sum_eq_zero fun x hx => sum_eq_zero fun y hy => by rw [tail0 t ht h v x y (mem_range.1 hx) (mem_range.1 hy), mul_zero])]
  refine sum_congr rfl fun v _ => ?_
  simp only [mask, ite_mul, zero_mul, sum_ite_irrel, sum_const_zero, sum_cut, zero_add]
  refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
  rw [z _ _ _ (mem_range.1 hx) (mem_range.1 hy), Nat.mul_mod_right, ite_eq_left rfl,
    pow_add 2 r 3, mul_comm ((2:ℕ)^r) (2^3), mul_assoc]

theorem Q_guarded {n lo r : ℕ} (hn : lo+(r+4) ≤ n) (M : Mat) (φ : ℕ → ℝ) :
    Q n lo (r+4) (rgt (r+3) (mask M)) φ = Q n lo 3 M (gated lo r φ) := by
  rw [Q_rgt (by omega), Q_mask (by omega)]

end
end Theory.KitaevCut.Window.Dual
