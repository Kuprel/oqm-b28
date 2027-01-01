import SaddleCircle

/-!
# Centered powers at the scale of the square root of the walk length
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

def base (n : ℕ) (t : ℝ) := castC (projector n t)

def frequency (n : ℕ) (t θ : ℝ) := turn n t θ • phase n t θ

def slope (n : ℕ) (t : ℝ) :=
  first (PairDecay.plain n t) (ink n t) (projector n t) (density n t)

def curvature (n : ℕ) (t : ℝ) := ray (mode n t) (ink n t * slope n t)

def gauss (n : ℕ) (t y : ℝ) :=
  Real.exp ((density n t / 2 + curvature n t - density n t^2 / 2)*(-y^2))

theorem gauss_pos (n : ℕ) (t y : ℝ) : 0 < gauss n t y := Real.exp_pos _

theorem gauss_eq (n : ℕ) (t y : ℝ) :
    (gauss n t y:ℂ) = Complex.exp (drift (imag y) (density n t) (curvature n t)) := by
  rw [gauss,Complex.ofReal_exp,drift,imag,mul_pow,Complex.I_sq]
  push_cast
  congr 1
  ring

theorem base_limit (ht : 0 < t) (n : ℕ) :
    Tendsto (fun k : ℕ => phase n t 0 ^ k) atTop (𝓝 (base n t)) := by
  simp_rw [phase_base,← map_pow]
  exact (castC_continuous.tendsto _).comp (plain_limit ht n)

theorem centered_powers (ht : 0 < t) (n : ℕ) (y : ℝ) (l : ℕ) :
    Tendsto (fun k : ℕ => frequency n t (angle y k)^(k-l))
      atTop (𝓝 ((gauss n t y:ℂ) • base n t)) := by
  let P := PairDecay.plain n t
  let A := ink n t
  let X := projector n t
  let Y := slope n t
  let a := density n t
  let b := curvature n t
  let Z := second P A X Y a b
  have hj : Jet (castC P) (castC A) (castC X) (castC Y) (castC Z) a b :=
    jet_eq (u:=mode n t) rfl (Drift.fixed ht (mode_good ht n)) (right_fixed ht n)
      (idem ht n) (mode_shift ht n) rfl rfl rfl rfl
  have hh : Tendsto (fun j : ℕ => castC P ^ j) atTop (𝓝 (base n t)) := by
    simpa only [phase_base] using base_limit ht n
  obtain ⟨M,hM⟩ := phase_bound ht n
  have hb : ∀ᶠ k : ℕ in atTop, ∀ j : ℕ,
      ‖(castC P + jump (imag y) k • castC A)^j‖ ≤ M := by
    refine Eventually.of_forall fun k j => ?_
    simpa only [phase_eq] using hM (angle y k) j
  simp_rw [frequency,turn_eq,phase_eq,gauss_eq]
  exact limit tendsto_id l tendsto_const_nhds tendsto_const_nhds (fun _ => by simp [imag])
    tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
    tendsto_const_nhds (Eventually.of_forall fun _ => hj) hh hb

end
end Theory.KitaevCut.Saddle
