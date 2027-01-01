import SaddlePowers

/-!
# The exponential expansion at angles of order one over the square root
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Saddle
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding PairDecay
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open scoped Real
variable {x y w d g M : ℝ} {l : ℕ}

def rest (w : ℂ) := if w = 0 then 1/2 else (Complex.exp w-1-w)/w^2

theorem rest_eq (w : ℂ) : Complex.exp w - 1 - w = w^2 * rest w := by
  by_cases hw : w = 0
  · simp [hw]
  simp [rest,hw]
  field_simp

theorem rest_bound (w : ℂ) : ‖rest w - 1/2‖ ≤ ‖w‖ * Real.exp ‖w‖ := by
  by_cases hw : w = 0
  · simp [hw,rest]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (norm_pos_iff.mpr hw))
  have he := Complex.norm_exp_sub_sum_le_norm_mul_exp w 3
  rw [show (∑ m ∈ range 3, w^m / m.factorial) = 1+w+w^2/2 by
    norm_num [sum_range_succ,Nat.factorial]] at he
  rw [← norm_pow,← norm_mul,mul_sub,← rest_eq,
    show Complex.exp w - 1 - w - w^2*(1/2) = Complex.exp w - (1+w+w^2/2) by ring]
  refine he.trans_eq ?_
  rw [norm_pow];ring

theorem rest_limit {f : ℕ → ℂ} (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun k => rest (f k)) atTop (𝓝 (1/2)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun k => ‖f k‖ * Real.exp ‖f k‖) atTop (𝓝 0) by
      simpa using hf.norm.mul hf.norm.rexp) (fun _ => norm_nonneg _) (fun _ => rest_bound _)

def step (k : ℕ) : ℝ := (Real.sqrt k)⁻¹

theorem step_limit {L : ℕ → ℕ} (hl : Tendsto L atTop atTop) :
    Tendsto (fun k => (step (L k):ℂ)) atTop (𝓝 0) := by
  have hr := (Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop.comp hl)).inv_tendsto_atTop
  simpa [step,Function.comp_def] using hr.ofReal

theorem scaled_sq (hk : 0 < k) : (k:ℂ)*(step k:ℂ)^2 = 1 := by
  have he : (k:ℝ)*(step k)^2 = 1 := by
    unfold step; rw [inv_pow,Real.sq_sqrt (by positivity),mul_inv_cancel₀ (by positivity)]
  exact_mod_cast he

def jump (x : ℂ) (k : ℕ) := Complex.exp (x * (step k:ℂ)) - 1

theorem jump_eq (x : ℂ) (k : ℕ) : jump x k =
    x * (step k:ℂ) + (x*(step k:ℂ))^2 * rest (x*(step k:ℂ)) := by
  rw [← rest_eq]
  unfold jump
  ring

theorem jump_limit {L : ℕ → ℕ} (hl : Tendsto L atTop atTop) (x : ℂ) :
    Tendsto (fun k => jump x (L k)) atTop (𝓝 0) := by
  unfold jump
  simpa using ((step_limit hl).const_mul x).cexp.sub_const 1

end
end Theory.KitaevCut.Saddle
