import PairDecayArc

/-!
# Recovering a coefficient by integrating on the circle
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

theorem orthogonal (i j : ℕ) :
    (∫ θ : ℝ in -π..π, ray θ^i * ray (-θ)^j) =
      if i = j then 2*(π:ℂ) else 0 := by
  let z := ((i:ℂ)-j)*Complex.I
  have he : (fun θ : ℝ => ray θ^i * ray (-θ)^j) =
      fun θ : ℝ => Complex.exp (z * θ) := by
    funext θ
    simp only [ray,← Complex.exp_natCast_mul,← Complex.exp_add,Complex.ofReal_neg,z]
    congr 1
    ring
  rw [he]
  split
  next h =>
    subst j
    simp [z,intervalIntegral.integral_const,Complex.real_smul]
    ring
  next h =>
    have hz : z ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast h)) Complex.I_ne_zero
    have h₁ : Complex.exp (z * (π:ℂ)) = Complex.exp (z * ((-π:ℝ):ℂ)) := by
      have h₂ := Complex.exp_int_mul_two_pi_mul_I ((i:ℤ)-j)
      rw [show z * (π:ℂ) = z * ((-π:ℝ):ℂ) +
        ((((i:ℤ)-j:ℤ):ℂ)) * (2*(π:ℂ)*Complex.I) by unfold z; push_cast; ring,
        Complex.exp_add,h₂,mul_one]
    rw [integral_exp_mul_complex hz,h₁,sub_self,zero_div]

theorem integral_value (P : ℕ[X]) (t : ℝ) (i : ℕ) :
    (∫ θ : ℝ in -π..π, val t θ P * ray (-θ)^i) =
      (P.coeff i:ℂ) * (t:ℂ)^i * (2*(π:ℂ)) := by
  let N := max P.natDegree i + 1
  have hN : P.natDegree < N := Nat.lt_succ_of_le (le_max_left _ _)
  have he : (fun θ : ℝ => val t θ P * ray (-θ)^i) = fun θ : ℝ =>
      ∑ j ∈ Finset.range N, (P.coeff j:ℂ) * (t:ℂ)^j * (ray θ^j * ray (-θ)^i) := by
    funext θ
    change eval₂ (Nat.castRingHom ℂ) (point t θ) P * ray (-θ)^i = _
    rw [eval₂_eq_sum_range' _ hN,Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [point,mul_pow,Nat.coe_castRingHom]
    ring
  rw [he,intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul,orthogonal]
    have hi : i ∈ Finset.range N := mem_range.mpr (Nat.lt_succ_of_le (le_max_right _ _))
    simp [hi]
  intro j _
  apply Continuous.intervalIntegrable
  unfold ray
  fun_prop

theorem continuous_value (P : ℕ[X]) (t : ℝ) (i : ℕ) :
    Continuous (fun θ : ℝ => val t θ P * ray (-θ)^i) := by
  have hc := P.continuous_eval₂ (Nat.castRingHom ℂ)
  refine (hc.comp (show Continuous (fun θ => point t θ) by unfold point ray;fun_prop)).mul ?_
  unfold ray
  fun_prop

end
end Theory.KitaevCut.PairDecay
