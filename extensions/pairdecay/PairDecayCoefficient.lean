import PairDecayKernel

/-!
# A bound for each individual mark count
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.PairDecay
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open scoped Real
open Polynomial MeasureTheory

variable {P Q : ℕ[X]} {M : ℝ}

def amplitude (P Q : ℕ[X]) (i : ℕ) (t : ℝ) := |(P.coeff i:ℝ) - Q.coeff i| * t^i

theorem difference_integral (P Q : ℕ[X]) (t : ℝ) (i : ℕ) :
    (∫ θ : ℝ in -π..π, (val t θ P - val t θ Q) * ray (-θ)^i) =
      ((((P.coeff i:ℝ)-Q.coeff i)*t^i*(2*π):ℝ):ℂ) := by
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub
    ((continuous_value P t i).intervalIntegrable _ _)
    ((continuous_value Q t i).intervalIntegrable _ _),integral_value,integral_value]
  push_cast
  ring

theorem bound_integral (ht : 0 < t) (hc : 0 < c) (hM : 0 ≤ M) (hk : 0 < k)
    (he : Arc P Q t c M k) (i : ℕ) :
    amplitude P Q i t * (2*π) ≤ M * (π / (Real.sqrt c * Real.sqrt k)) := by
  let f := fun θ => (val t θ P - val t θ Q) * ray (-θ)^i
  have ho : ∀ θ ∈ Set.Ioc (-π) π, ‖f θ‖ ≤ M * kernel c k θ := by
    intro θ hθ
    obtain ⟨h1,h2⟩ := he θ (abs_le.mpr ⟨hθ.1.le,hθ.2⟩)
    unfold f
    rw [norm_mul,norm_pow,ray_norm,one_pow,mul_one]
    exact h2.trans (mul_le_mul_of_nonneg_left (power_kernel hc h1 _) hM)
  have hi := intervalIntegral.norm_integral_le_of_norm_le
    (show -π ≤ π from neg_le_self Real.pi_pos.le)
    (Eventually.of_forall ho) ((continuous_const.mul (continuous_kernel c k)).intervalIntegrable (μ:=volume) _ _)
  unfold f at hi
  rw [difference_integral,Complex.norm_real,Real.norm_eq_abs,abs_mul,
    abs_of_pos (by positivity : 0 < 2*π),abs_mul,abs_of_pos (pow_pos ht i),
    intervalIntegral.integral_const_mul] at hi
  exact hi.trans (mul_le_mul_of_nonneg_left (integral_kernel hc hk _ _) hM)

theorem arc_coefficient (ht : 0 < t) (hc : 0 < c) (hM : 0 ≤ M) (hk : 0 < k)
    (he : Arc P Q t c M k) (i : ℕ) :
    Real.sqrt k * amplitude P Q i t ≤ M/(2*Real.sqrt c) := by
  have hb := bound_integral ht hc hM hk he i
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at hb
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ Real.pi_pos
  linarith only [hb]

end
end Theory.KitaevCut.PairDecay
