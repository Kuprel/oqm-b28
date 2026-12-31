import PairDecayUniform

/-!
# The two possible loop weights give a quadratic loss on a circle
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.PairDecay
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

variable {θ : ℝ}
open scoped Real

def ray (θ : ℝ) := Complex.exp ((θ:ℂ)*Complex.I)
def mix (a b θ : ℝ) := (a:ℂ) + (b:ℂ)*ray θ

theorem ray_norm (θ : ℝ) : ‖ray θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ

theorem mix_bound (ha : 0 ≤ a) (hb : 0 ≤ b) (θ : ℝ) : ‖mix a b θ‖ ≤ a+b := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,ray_norm,mul_one,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg ha,Real.norm_of_nonneg hb]

theorem mix_square (a b θ : ℝ) :
    ‖mix a b θ‖^2 = a^2 + b^2 + 2*(a*b)*Real.cos θ := by
  rw [mix,← Complex.normSq_eq_norm_sq,Complex.normSq_add,
    Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,norm_mul,ray_norm,mul_one]
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs,Complex.re_ofReal_mul,
    Complex.conj_re,ray,Complex.exp_ofReal_mul_I_re]
  ring

theorem from_square (hp : 0 < p)
    (he : z^2 ≤ p^2 - 2*p*h) : z+h ≤ p := by
  have hh : p^2-z^2 ≤ 2*p*(p-z) := by nlinarith only [sq_nonneg (p-z)]
  apply le_of_mul_le_mul_left _ hp
  linarith only [hh,he]

theorem drop (ha : 0 < a) (hb : 0 < b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ θ : ℝ, |θ| ≤ π → ‖mix a b θ‖ + δ*θ^2 ≤ a+b := by
  refine ⟨a*b*(2/π^2)/(a+b),by positivity,fun θ hθ => ?_⟩
  apply from_square (add_pos ha hb)
  rw [mix_square]
  have he : (a+b)*(a*b*(2/π^2)/(a+b)) = a*b*(2/π^2) :=
    mul_div_cancel₀ _ (add_pos ha hb).ne'
  have hq := mul_le_mul_of_nonneg_left (Real.cos_le_one_sub_mul_cos_sq hθ)
    (mul_pos ha hb).le
  linarith only [hq,congrArg (fun x => x*θ^2) he]

end
end Theory.KitaevCut.PairDecay
