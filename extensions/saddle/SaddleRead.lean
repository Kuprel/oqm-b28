import SaddleComparison

/-!
# Reading the singleton and vacuum entries of the exterior product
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
variable {ι : Type} [Fintype ι] [DecidableEq ι]


variable {u v : Vec n} {θ : ℝ}

open Polynomial

def rows : (n : ℕ) → CVec n →L[ℂ] ℂ :=
  Nat.rec (motive:=fun n => CVec n →L[ℂ] ℂ) 0 (fun n f =>
    f.comp (ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Cube (n+1) => ℂ) (Sum.inl i))) +
      ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Cube (n+1) => ℂ) (Sum.inr (vac n)))

theorem rows_one (n : ℕ) (t θ : ℝ) (x : Colors n) :
    rows n (fun i => val t θ (x i)) = val t θ (oneSite x) := by
  induction n with
  | zero => exact (map_zero (val t θ)).symm
  | succ n ih =>
    change rows n (fun i => val t θ (x (.inl i))) + val t θ (x (.inr (vac n))) =
      val t θ (oneSite (x ∘ Sum.inl) + x (.inr (vac n)))
    rw [map_add,← ih]
    rfl

def observe (U : CMat n) : ℂ := rows n (fun i => U i (vac n))

theorem observe_cont (n : ℕ) : Continuous (observe (n:=n)) :=
  (rows n).continuous.comp (continuous_pi fun i =>
    (continuous_apply (vac n)).comp (continuous_apply i))

theorem observe_sub (U V : CMat n) : observe (U - V) = observe U - observe V :=
  map_sub (rows n) (fun i => U i (vac n)) (fun i => V i (vac n))

theorem observe_scale (U : CMat n) (c : ℂ) : observe (c • U) = c * observe U :=
  map_smul (rows n) c (fun i => U i (vac n))

theorem observe_pair (x y : CVec n) : observe (vecMulVec x y) = rows n x * y (vac n) := by
  have he : (fun i => vecMulVec x y i (vac n)) = y (vac n) • x :=
    funext fun i => mul_comm _ _
  rw [observe,he,map_smul,smul_eq_mul,mul_comm]

theorem val_real (t : ℝ) (P : ℕ[X]) : val t 0 P = (put t P:ℂ) := by
  have he : val t 0 = Complex.ofRealHom.comp (put t) := by
    apply Polynomial.ringHom_ext
    · intro a
      rw [at_C,RingHom.comp_apply,put_C]
      exact (Complex.ofReal_natCast a).symm
    · rw [at_X,RingHom.comp_apply,put_X,PairDecay.point]
      change _ = (t:ℂ)
      simp [PairDecay.ray]
  rw [he]
  rfl

def combine (x y : CVec n) (d : ℝ) := wedge x y - (d:ℂ) • vecMulVec x x

def signedVal (n k : ℕ) (d t θ : ℝ) :=
  val t θ (chosenEmpty n k) - val t θ (chosenSingle n k) - (d:ℂ)*val t θ (bothStarts n k)

def centeredVal (n k : ℕ) (d t θ : ℝ) :=
  turn n t θ ^ (2*k) * (growth n t:ℂ)⁻¹^(2*k) * signedVal n k d t θ

theorem observe_combined (n k : ℕ) (d t θ : ℝ) :
    observe (combine (track n t θ k) (tagged n t θ k) d) = centeredVal n k d t θ := by
  have h (x : Colors n) : rows n (normalized n k t θ x) =
      (growth n t:ℂ)⁻¹^k * val t θ (oneSite x) := by
    rw [← rows_one]
    exact map_smul (rows n) _ _
  rw [combine,observe_sub,wedge,observe_sub,observe_scale,observe_pair,observe_pair,observe_pair]
  simp only [track,tagged,paths,labelled,map_smul,smul_eq_mul,h,Pi.smul_apply]
  simp only [normalized,centeredVal,signedVal,chosenEmpty,chosenSingle,bothStarts,
    map_mul,mul_comm 2 k,pow_mul]
  ring

end
end Theory.KitaevCut.Saddle
