import OddsFourier

/-!
# Adjacent indices at a changing saddle
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Odds
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding PairDecay Saddle Band Moving
open scoped Real
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y w d M θ : ℝ} {l : ℕ}
variable {T : ℕ → ℝ} {L : ℕ → ℕ}

open MeasureTheory
variable {I : ℕ → ℕ}

def sumMode (n : ℕ) (t : ℝ) := mode n t ⬝ᵥ (1 : Vec n)
def integrand (n : ℕ) (t y : ℝ) := gauss n t y * sumMode n t

theorem leading (n : ℕ) (t : ℝ) (u : Cube n) :
    leadVec n t u = ((sumMode n t * mode n t u : ℝ):ℂ) := by
  have he := congrFun (project_act (mode n t) (1:Vec n)) u
  rw [Pi.smul_apply,smul_eq_mul] at he
  rw [sumMode,← he,leadVec,base,projector]
  simp [mulVec,dotProduct,castC]

theorem phase_at (u : Cube n) (k i j : ℕ) (t θ : ℝ) (he : k*density n t = (i:ℝ)) :
    sample u k (i+j) t θ = track n t θ k u * PairDecay.ray (-θ)^j := by
  have hh : turn n t θ ^ k = PairDecay.ray (-θ)^i := by
    simp only [turn,PairDecay.ray,← Complex.exp_natCast_mul]
    congr 1
    have eq := congrArg Complex.ofReal he
    push_cast at eq ⊢
    rw [← eq]
    ring
  rw [sample,track,hh,Pi.smul_apply,smul_eq_mul,paths,normalized,pow_add]
  ring

theorem along (hn : 0 < n) (ht : 0 < t) (hT : Tendsto T atTop (𝓝 t))
    (hL : Tendsto L atTop atTop)
    (hi : ∀ᶠ k in atTop, (L k:ℝ)*density n (T k) = (I k:ℝ))
    (u : Cube n) (j : ℕ) (y : ℝ) :
    Tendsto (fun k => wide u (L k) (I k+j) (T k) y) atTop
      (𝓝 ((integrand n t y * mode n t u : ℝ):ℂ)) := by
  have h := act_limit (centered hn ht hT hL y 0) (tendsto_const_nhds (x:=(1 : CVec n)))
  rw [smul_mulVec] at h
  have h1 := tendsto_pi_nhds.mp h u
  have h2 := ((ray_cont.tendsto _).comp ((angle_cont y).comp hL).neg).pow j
  rw [neg_zero,show PairDecay.ray 0 = 1 by simp [PairDecay.ray],one_pow] at h2
  have hh := h1.mul h2
  change Tendsto _ _ (𝓝 (((gauss n t y:ℂ) • leadVec n t) u * 1)) at hh
  rw [Pi.smul_apply,smul_eq_mul,leading,mul_one,Complex.ofReal_mul,← mul_assoc] at hh
  rw [integrand,Complex.ofReal_mul,Complex.ofReal_mul]
  refine hh.congr' ?_
  filter_upwards [hi,hL.eventually (window_large y)] with k hk hl
  rw [wide,Set.indicator_of_mem hl,phase_at _ _ _ _ _ _ hk,track_eq]
  rfl

end
end Theory.KitaevCut.Odds
