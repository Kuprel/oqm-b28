import MovingIntegral

/-!
# A signed local limit for moving sequences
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

open MeasureTheory
variable {I : ℕ → ℕ} {u : Vec n}

theorem local_limit (hn : 0 < n) (ht : 0 < t) (hT : Tendsto T atTop (𝓝 t))
    (hL : Tendsto L atTop atTop)
    (hI : ∀ᶠ k in atTop, |Band.offset n (T k) (L k) (I k)| ≤ 1)
    (hu : Good (D t n) u (signed n t)) (d : ℝ) :
    Integrable (Band.weight n t (Saddle.amplitude u d)) volume ∧
    Tendsto (fun k : ℕ => √(L k) * Band.coefficient n (L k) (I k) d (T k)) atTop
      (𝓝 (∫ y : ℝ, Band.weight n t (Saddle.amplitude u d) y)) := by
  apply integrated hn ht hT hL
  intro y
  apply wide_along hL hI
  simpa only [Band.weight,Complex.ofReal_mul,Complex.ofReal_pow] using
    signed_along hn ht hT hL hu d y

def response (u : Vec n) := (1-u ⬝ᵥ (direction n *ᵥ u))/(2*odds u)
def mass (u : Vec n) := odds u * record (project u)^2

theorem mass_pos (hn : 0 < n) (ht : 0 < t) (hu : Good (D t n) u s) : 0 < mass u :=
  mul_pos (odds_positive hn ht hu) (sq_pos_of_pos (start_pos ht hu))

theorem amp (hn : 0 < n) (ht : 0 < t) (hu : Good (D t n) u s) (d : ℝ) :
    Saddle.amplitude u d = (response u-d) * mass u := by
  have hh := odds_positive hn ht hu
  unfold Saddle.amplitude response mass
  field_simp

theorem all_limits (hn : 0 < n) (ht : 0 < t) (hT : Tendsto T atTop (𝓝 t))
    (hL : Tendsto L atTop atTop)
    (hI : ∀ᶠ k in atTop, |Band.offset n (T k) (L k) (I k)| ≤ 1)
    (hu : Good (D t n) u (signed n t)) :
    ∃ z : ℝ, 0 < z ∧ ∀ d : ℝ, Tendsto
      (fun k : ℕ => √(L k) * Band.coefficient n (L k) (I k) d (T k)) atTop
      (𝓝 ((response u-d) * z)) := by
  have h := (local_limit hn ht hT hL hI hu (response u-1)).1
  rw [amp hn ht hu,sub_sub_cancel,one_mul] at h
  refine ⟨_,total_pos (mass_pos hn ht hu) h,fun d => ?_⟩
  have he : (∫ y : ℝ, Band.weight n t (Saddle.amplitude u d) y) =
      (response u - d) * ∫ y : ℝ, Band.weight n t (mass u) y := by
    rw [← integral_const_mul]
    congr 1
    funext y
    rw [Band.weight,Band.weight,amp hn ht hu,mul_left_comm]
  rw [← he]
  exact (local_limit hn ht hT hL hI hu d).2

end
end Theory.KitaevCut.Moving
