import SaddleSlope

/-!
# Powers of the walk at a complex argument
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

theorem norm_le {P : Matrix ι ι ℝ} {U : Matrix ι ι ℂ} (h : Controls P U) : ‖U‖ ≤ ‖P‖ := by
  rw [Matrix.linfty_opNorm_def,Matrix.linfty_opNorm_def]
  apply NNReal.coe_le_coe.mpr
  refine Finset.sup_mono_fun fun i _ => Finset.sum_le_sum fun j _ => ?_
  exact NNReal.coe_le_coe.mp ((h i j).trans (le_abs_self _))

theorem phase_bound (ht : 0 < t) (n : ℕ) :
    ∃ M : ℝ, ∀ θ : ℝ, ∀ j : ℕ, ‖(phase n t θ)^j‖ ≤ M := by
  obtain ⟨M,h⟩ := (plain_limit ht n).norm.bddAbove_range
  exact ⟨M,fun θ j => (norm_le (control_pow (phase_control ht n θ) j)).trans
    (h (Set.mem_range_self j))⟩

def imag (y : ℝ) := (y:ℂ)*Complex.I

def angle (y : ℝ) (k : ℕ) := y * step k
def turn (n : ℕ) (t θ : ℝ) := PairDecay.ray (-(density n t*θ))

theorem turn_norm (n : ℕ) (t θ : ℝ) : ‖turn n t θ‖ = 1 := ray_norm _

theorem turn_eq (n : ℕ) (t y : ℝ) (k : ℕ) :
    turn n t (angle y k) = center (imag y) (density n t) k := by
  rw [turn,angle,PairDecay.ray,center,imag,Complex.ofReal_neg,Complex.ofReal_mul,
    Complex.ofReal_mul]
  congr 1
  ring

theorem phase_eq (n : ℕ) (t y : ℝ) (k : ℕ) :
    phase n t (angle y k) =
      castC (PairDecay.plain n t) + jump (imag y) k • castC (ink n t) := by
  ext i j
  change mix _ _ _ = (PairDecay.plain n t i j:ℂ) + jump (imag y) k * (weighted n t i j:ℂ)
  rw [mix,split_plain,Complex.ofReal_add,PairDecay.ray,jump,imag,angle,Complex.ofReal_mul,
    mul_right_comm (y:ℂ) Complex.I]
  ring

theorem phase_base (n : ℕ) (t : ℝ) : phase n t 0 = castC (PairDecay.plain n t) := by
  simpa [angle,jump,imag] using phase_eq n t 0 0

theorem angle_cont (y : ℝ) : Tendsto (angle y) atTop (𝓝 0) := by
  unfold angle
  simpa [Function.comp_def] using ((Complex.continuous_re.tendsto 0).comp (step_limit tendsto_id)).const_mul y

end
end Theory.KitaevCut.Saddle
