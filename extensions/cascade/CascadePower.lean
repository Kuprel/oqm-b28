import CascadeInteger

/-!
# A power lower bound for the number of violations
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

variable {v l B : ℕ}

theorem power_bound (hv : 4 ≤ v) (he : Real.exp g ^ v = (n:ℝ)+1)
    (hg : 6*B < g) (hh : g*((n:ℝ)+1) ≤ 6 * Real.exp g * (l:ℝ)) :
    B^v * (n+1)^(v-1) < l^v := by
  have hp : 0 < (n:ℝ)+1 := by positivity
  have ht : (B:ℝ)*((n:ℝ)+1) < Real.exp g * l := by
    linarith only [hh,mul_lt_mul_of_pos_right hg hp]
  have hv' : v ≠ 0 := by omega
  have hl := pow_lt_pow_left₀ ht (by positivity) hv'
  rw [mul_pow,mul_pow,he] at hl
  have h : ((n:ℝ)+1)^v = ((n:ℝ)+1)^(v-1) * ((n:ℝ)+1) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  rw [h,← mul_assoc,mul_comm ((n:ℝ)+1)] at hl
  have he' := lt_of_mul_lt_mul_right hl hp.le
  exact_mod_cast he'

theorem exponent (hv : 4 ≤ v) :
    Tendsto (fun n : ℕ => Real.log ((n:ℝ)+1)/(v:ℝ)) atTop atTop := by
  have hh : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n : ℕ => show (n:ℝ) ≤ n+1 by linarith) tendsto_natCast_atTop_atTop
  have hv' : 0 < (v:ℝ) := by exact_mod_cast (show 0 < v by omega)
  exact (Real.tendsto_log_atTop.comp hh).atTop_div_const hv'

theorem scale_power (hv : 4 ≤ v) (hn : 80 ≤ n) :
    9 * Real.exp (Real.log ((n:ℝ)+1)/(v:ℝ)) ^ 2 ≤ (n:ℝ)+1 := by
  have hh := div_le_div_of_nonneg_left (Real.log_nonneg (show 1 ≤ (n:ℝ)+1 from le_add_of_nonneg_left (Nat.cast_nonneg _))) (by norm_num : (0:ℝ) < 4)
    (show (4:ℝ) ≤ v by exact_mod_cast hv)
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr hh) 2)
      (by norm_num : (0:ℝ) ≤ 9)).trans (scale_large hn)

theorem power_allowance (hv : 4 ≤ v) (m n : ℕ) :
    (allowance m n:ℝ) ≤ ((v:ℝ)*m/Real.log 2) * (Real.log ((n:ℝ)+1)/(v:ℝ)) := by
  have hv' : 0 < (v:ℝ) := by exact_mod_cast (show 0 < v by omega)
  apply (allowance_bound m n).trans_eq
  field_simp

theorem Tail.many (hv : 4 ≤ v) (ht : Tail a b ((v:ℝ)*m/Real.log 2)) (B : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ k in atTop,
      B^v * (n+1)^(v-1) < (tally n k a b (allowance m n))^v := by
  have hv' : 0 < (v:ℝ) := by exact_mod_cast (show 0 < v by omega)
  obtain ⟨G,_,h⟩ := ht
  filter_upwards [h,(exponent hv).eventually (eventually_ge_atTop G),
    (exponent hv).eventually (eventually_gt_atTop (6*(B:ℝ))),eventually_ge_atTop 80] with n hn hg hg' h80
  filter_upwards [hn] with k hk
  have hh := hk _ hg (scale_power hv h80) _ (Nat.cast_nonneg _) (power_allowance hv m n)
  refine power_bound hv ?_ hg' hh
  rw [← Real.exp_natCast_mul,mul_div_cancel₀ _ hv'.ne',Real.exp_log (by positivity)]

theorem single_sparse (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (m B : ℕ) (hv : 4 ≤ v)
    (test : ∃ᶠ n : ℕ in atTop, ∃ᶠ k in atTop,
      (tally n k rootLimit lastLimit (allowance m n))^v ≤ B^v * (n+1)^(v-1)) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  by_contra hf
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha := global_tail hp hf (by positivity : 0 ≤ (v:ℝ)*m/Real.log 2)
  obtain ⟨n,hn,hh⟩ := (test.and_eventually (ha.many hv B)).exists
  obtain ⟨k,hk,he⟩ := (hn.and_eventually hh).exists
  exact he.not_ge hk

end
end Theory.KitaevCut.Cascade
