import SaddleLocal

/-!
# Fourier extraction of the signed surplus
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Band
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding PairDecay Saddle
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open scoped Real
open Polynomial MeasureTheory
variable {x y w d g M θ : ℝ} {l : ℕ}

def net (n k i : ℕ) (d : ℝ) : ℝ := ((chosenEmpty n k).coeff i:ℝ) -
  (chosenSingle n k).coeff i - d*(bothStarts n k).coeff i

def sample (n k i : ℕ) (d t θ : ℝ) :=
  (growth n t:ℂ)⁻¹^(2*k) * (signedVal n k d t θ * PairDecay.ray (-θ)^i)

theorem sample_cont (n k i : ℕ) (d t : ℝ) : Continuous (sample n k i d t) := by
  have h (P : ℕ[X]) := continuous_value P t i
  unfold sample signedVal
  simp_rw [sub_mul,mul_assoc (d:ℂ)]
  exact continuous_const.mul (((h _).sub (h _)).sub (continuous_const.mul (h _)))

theorem raw_integral (n k i : ℕ) (d t : ℝ) :
    (∫ θ : ℝ in -π..π, signedVal n k d t θ * PairDecay.ray (-θ)^i) =
      ((net n k i d * t^i * (2*π):ℝ):ℂ) := by
  have h (P : ℕ[X]) := continuous_value P t i
  unfold signedVal
  simp_rw [sub_mul,mul_assoc (d:ℂ)]
  have h1 : Continuous (fun θ => val t θ (chosenEmpty n k) * PairDecay.ray (-θ)^i -
      val t θ (chosenSingle n k) * PairDecay.ray (-θ)^i) := (h _).sub (h _)
  have h2 : Continuous (fun θ => (d:ℂ) * (val t θ (bothStarts n k) * PairDecay.ray (-θ)^i)) :=
    continuous_const.mul (h _)
  rw [intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
    intervalIntegral.integral_sub ((h _).intervalIntegrable _ _) ((h _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,integral_value,integral_value,integral_value,net]
  push_cast
  ring

def coefficient (n k i : ℕ) (d t : ℝ) :=
  (growth n t)⁻¹^(2*k) * (net n k i d * t^i * (2*π))

theorem sample_integral (n k i : ℕ) (d t : ℝ) :
    (∫ θ : ℝ in -π..π, sample n k i d t θ) = (coefficient n k i d t:ℂ) := by
  unfold sample
  rw [intervalIntegral.integral_const_mul,raw_integral,coefficient]
  push_cast
  rfl

def extent (k : ℕ) := π * Real.sqrt k

def window (k : ℕ) := Set.Ioc (-extent k) (extent k)

def wide (n k i : ℕ) (d t : ℝ) :=
  (window k).indicator (fun y => sample n k i d t (angle y k))

theorem wide_measurable (n k i : ℕ) (d t : ℝ) : AEStronglyMeasurable (wide n k i d t) volume := by
  have h : Continuous (fun y => angle y k) := continuous_id.mul continuous_const
  exact ((sample_cont n k i d t).comp h).aestronglyMeasurable.indicator measurableSet_Ioc

end
end Theory.KitaevCut.Band
