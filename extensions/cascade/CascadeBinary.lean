import CascadeTail

/-!
# Allowing any multiple of the binary logarithm
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Cascade
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open scoped Real
variable {u v : Vec n} {x y w d g M : ℝ}

open scoped Classical

def allowance (m n : ℕ) := m * Nat.log 2 (n+1)

theorem binary_bound (n : ℕ) : (Nat.log 2 (n+1):ℝ)*Real.log 2 ≤ Real.log ((n:ℝ)+1) := by
  have h := Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)
  have he : (2:ℝ)^(Nat.log 2 (n+1)) ≤ (n:ℝ)+1 := by exact_mod_cast h
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) he

theorem allowance_bound (m n : ℕ) :
    (allowance m n:ℝ) ≤ (4*m/Real.log 2) * (Real.log ((n:ℝ)+1)/4) := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [allowance,Nat.cast_mul]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left (binary_bound n) (Nat.cast_nonneg (α:=ℝ) m)]

theorem scale_limit :
    Tendsto (fun n : ℕ => Real.log ((n:ℝ)+1)/4) atTop atTop := by
  have hh : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n : ℕ => show (n:ℝ) ≤ n+1 by linarith) tendsto_natCast_atTop_atTop
  exact (Real.tendsto_log_atTop.comp hh).atTop_div_const (by norm_num : (0:ℝ) < 4)

theorem scale_large (hn : 80 ≤ n) :
    9 * Real.exp (Real.log ((n:ℝ)+1)/4) ^ 2 ≤ (n:ℝ)+1 := by
  let g := Real.log ((n:ℝ)+1)/4
  have hp : 0 < (n:ℝ)+1 := by positivity
  have hh : (Real.exp g ^ 2)^2 = (n:ℝ)+1 := by
    rw [sq, sq,← Real.exp_add,← Real.exp_add,
      show (g+g)+(g+g) = Real.log ((n:ℝ)+1) by unfold g;ring,Real.exp_log hp]
  have he : 9 ≤ Real.exp g ^ 2 := by
    apply (sq_le_sq₀ (by norm_num) (by positivity)).mp
    rw [hh]
    linarith only [show (80:ℝ) ≤ n by exact_mod_cast hn]
  exact (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ Real.exp g ^ 2)).trans_eq
    ((sq _).symm.trans hh)

theorem binary_count (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (fail : ¬ ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ k in atTop,
      0 < tally n k rootLimit lastLimit (allowance m n) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨G,hG,h⟩ := global_tail hp fail (by positivity : 0 ≤ 4*m/Real.log 2)
  filter_upwards [h,scale_limit.eventually (eventually_ge_atTop G),
    eventually_ge_atTop 80] with n hn hg h80
  filter_upwards [hn] with k hk
  have hh := hk _ hg (scale_large h80) _ (Nat.cast_nonneg _) (allowance_bound m n)
  have hg₀ : 0 < Real.log ((n:ℝ)+1)/4 := (show (0:ℝ) < 1 by norm_num).trans_le (hG.trans hg)
  apply Nat.pos_of_ne_zero
  intro h0
  rw [h0,Nat.cast_zero,mul_zero] at hh
  exact (show 0 < Real.log ((n:ℝ)+1)/4 * ((n:ℝ)+1) by positivity).not_ge hh

end
end Theory.KitaevCut.Cascade
