import MovingSlices

/-!
# Signed Gaussian limit at varying positive radii
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Moving
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding PairDecay Saddle Band
open scoped Real
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y w d M θ : ℝ} {l : ℕ}
variable {T : ℕ → ℝ} {L : ℕ → ℕ}

theorem both_moves (hn : 0 < n) (ht : 0 < t) (hT : Tendsto T atTop (𝓝 t))
    (hL : Tendsto L atTop atTop) (y : ℝ) :
    Tendsto (fun k => Saddle.both n (T k) (angle y (L k)) (L k)) atTop
      (𝓝 ((gauss n t y:ℂ)^2 • vecMulVec (leadVec n t) (leadVec n t))) := by
  have hc : Continuous (fun v : CVec n => vecMulVec v v) :=
    continuous_id.matrix_vecMulVec continuous_id
  have H := (hc.tendsto _).comp (steps_limit hn ht hT hL y 0)
  simp only [smul_vecMulVec,vecMulVec_smul,smul_smul,← pow_two] at H
  exact H

theorem near_both (hn : 0 < n) (ht : 0 < t) (hT : Tendsto T atTop (𝓝 t))
    (hL : Tendsto L atTop atTop) (y : ℝ) :
    Tendsto (fun k => Saddle.both n (T k) (angle y (L k)) (L k) - (gauss n t y:ℂ)^2 • Saddle.both n t 0 k)
      atTop (𝓝 0) := by
  have h := (both_moves hn ht hT hL y).sub ((both_limit ht n 0).const_smul ((gauss n t y:ℂ)^2))
  simpa only [gauss_zero,Complex.ofReal_one,one_pow,one_smul,angle_zero,sub_self] using h

theorem near_val (hn : 0 < n) (ht : 0 < t) (hT : Tendsto T atTop (𝓝 t))
    (hL : Tendsto L atTop atTop) (y d : ℝ) :
    Tendsto (fun k => centeredVal n (L k) d (T k) (angle y (L k)) -
        (gauss n t y:ℂ)^2 * centeredVal n k d t 0) atTop (𝓝 0) := by
  have h := (wedges_along hn ht hT hL y).sub ((near_both hn ht hT hL y).const_smul (d:ℂ))
  rw [smul_zero,sub_zero] at h
  have h0 : observe (0 : CMat n) = 0 := map_zero (rows n)
  have hh := ((observe_cont n).tendsto 0).comp h
  rw [h0] at hh
  refine hh.congr' (Eventually.of_forall fun k => ?_)
  simp only [Function.comp_def,← observe_combined,Saddle.combine,Saddle.both,smul_sub,observe_scale,observe_sub]
  ring

variable {u : Vec n}

theorem signed_along (hn : 0 < n) (ht : 0 < t) (hT : Tendsto T atTop (𝓝 t))
    (hL : Tendsto L atTop atTop)
    (hu : Good (D t n) u (signed n t)) (d y : ℝ) :
    Tendsto (fun k => centeredVal n (L k) d (T k) (angle y (L k))) atTop
      (𝓝 ((gauss n t y:ℂ)^2 * (Saddle.amplitude u d:ℂ))) := by
  have hh := (near_val hn ht hT hL y d).add ((real_limit ht hu d).const_mul ((gauss n t y:ℂ)^2))
  simpa only [zero_add,sub_add_cancel] using hh

end
end Theory.KitaevCut.Moving
