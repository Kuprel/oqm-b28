import OddsLocal

/-!
# One walk and two adjacent mark counts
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

def initial (n k i : ℕ) := number (vac n) k i + (oneSite (half n k)).coeff i
def nextHome (n k i : ℕ) := number (vac n) k (i+1)
def quotient (n k i : ℕ) := (initial n k i : ℝ)/(nextHome n k i : ℝ)
def share (k i : ℕ) := (i:ℝ)/k

theorem extract (v : Colors n) (i : ℕ) :
    ((oneSite v).coeff i:ℝ) = singleSum (fun j => ((v j).coeff i:ℝ)) := by
  induction n with
  | zero => simp [oneSite,singleSum]
  | succ n ih =>
    change ((oneSite (v ∘ Sum.inl) + v (Sum.inr (vac n))).coeff i:ℝ) = _
    rw [Polynomial.coeff_add,Nat.cast_add,ih]
    rfl

theorem factor_step (n k i : ℕ) (t : ℝ) :
    factor n k (i+1) t = t * factor n k i t := by
  unfold factor; rw [pow_succ]; ring

theorem limits (hn : 0 < n) (ht : 0 < t) (hT : Tendsto T atTop (𝓝 t))
    (hL : Tendsto L atTop atTop)
    (hi : ∀ᶠ k in atTop, (L k:ℝ)*density n (T k) = (I k:ℝ)) :
    ∃ z : ℝ, 0 < z ∧
      Tendsto (fun k => factor n (L k) (I k+1) (T k) *
        (nextHome n (L k) (I k):ℝ)) atTop (𝓝 z) ∧
      Tendsto (fun k => factor n (L k) (I k+1) (T k) *
        (initial n (L k) (I k):ℝ)) atTop (𝓝 ((1+signed n t)*z)) := by
  let z := ∫ y : ℝ, integrand n t y
  obtain ⟨hv,hh⟩ := scaled hn ht hT hL hi (vac n) 1
  have hz : 0 < z := scale_positive ht _ hv
  have hp := mode_pos ht n (vac n)
  refine ⟨z*mode n t (vac n),mul_pos hz hp,hh,?_⟩
  have he : Tendsto (fun k => factor n (L k) (I k) (T k) •
      (fun u => (number u (L k) (I k):ℝ) : Vec n)) atTop (𝓝 (z • mode n t)) := by
    exact tendsto_pi_nhds.mpr (fun u => (scaled hn ht hT hL hi u 0).2)
  have hc := hT.mul ((tendsto_pi_nhds.mp he (vac n)).add ((single_limit.tendsto _).comp he))
  have hm : t*(z*mode n t (vac n)+z*singleSum (mode n t)) =
      (1+signed n t)*(z*mode n t (vac n)) := by
    rw [mode_identity ht (mode_good ht n),odds]
    field_simp
    ring
  rw [single_scale,Pi.smul_apply,smul_eq_mul,hm] at hc
  refine hc.congr' (Eventually.of_forall fun k => ?_)
  simp only [Function.comp_apply,Pi.smul_apply,smul_eq_mul,single_scale,initial,Nat.cast_add,
    factor_step,extract,number]
  ring

end
end Theory.KitaevCut.Odds
