import SaddleRead

/-!
# Comparison for the full signed polynomial including the unmarked pair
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

def both (n : ℕ) (t θ : ℝ) (k : ℕ) := vecMulVec (track n t θ k) (track n t θ k)

theorem both_limit (ht : 0 < t) (n : ℕ) (y : ℝ) :
    Tendsto (fun k => both n t (angle y k) k) atTop
      (𝓝 ((gauss n t y:ℂ)^2 • vecMulVec (leadVec n t) (leadVec n t))) := by
  have hc : Continuous (fun v : CVec n => vecMulVec v v) :=
    continuous_id.matrix_vecMulVec continuous_id
  have H := (hc.tendsto _).comp (track_limit ht n y 0)
  simp only [smul_vecMulVec,vecMulVec_smul,smul_smul,← sq] at H
  exact H

theorem compare_both (ht : 0 < t) (n : ℕ) (y : ℝ) :
    Tendsto (fun k => both n t (angle y k) k - (gauss n t y:ℂ)^2 • both n t 0 k)
      atTop (𝓝 0) := by
  have h := (both_limit ht n y).sub ((both_limit ht n 0).const_smul ((gauss n t y:ℂ)^2))
  simpa only [gauss_zero,Complex.ofReal_one,one_pow,one_smul,angle_zero,sub_self] using h

theorem compare_val (hn : 0 < n) (ht : 0 < t) (y d : ℝ) :
    Tendsto (fun k => centeredVal n k d t (angle y k) -
        (gauss n t y:ℂ)^2 * centeredVal n k d t 0) atTop (𝓝 0) := by
  have h := (compare_wedge hn ht y).sub ((compare_both ht n y).const_smul (d:ℂ))
  rw [smul_zero,sub_zero] at h
  have h0 : observe (0 : CMat n) = 0 := map_zero (rows n)
  have hh := ((observe_cont n).tendsto 0).comp h
  rw [h0] at hh
  refine hh.congr' (Eventually.of_forall fun k => ?_)
  simp only [Function.comp_def,← observe_combined,combine,both,smul_sub,observe_scale,observe_sub]
  ring

def amplitude (u : Vec n) (d : ℝ) :=
  (1 - u ⬝ᵥ (direction n *ᵥ u) - 2*d*odds u) * record (project u)^2 / 2

theorem amplitude_pos (hn : 0 < n) (ht : 0 < t) (hu : Good (D t n) u s)
    (he : ∀ᶠ k in atTop, d + 1 < excess n k t) : 0 < amplitude u d := by
  have hm := odds_positive hn ht hu
  have h := le_of_tendsto_of_tendsto tendsto_const_nhds (excess_limit hn ht hu)
    (he.mono fun _ hk => hk.le)
  rw [le_div_iff₀ (by positivity)] at h
  have h1 : 0 < 1 - u ⬝ᵥ (direction n *ᵥ u) - 2*d*odds u := by linarith only [h,hm]
  exact half_pos (mul_pos h1 (sq_pos_of_pos (start_pos ht hu)))

end
end Theory.KitaevCut.Saddle
