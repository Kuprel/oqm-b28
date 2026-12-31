import AccumWord
import AccumRate

/-!
# The contributions near the far end vanish after applying the charge
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Accum
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

variable {u : Vec n}

theorem products {f g : ℕ → Mat n}
    (hf : Tendsto (fun k : ℕ => (k:ℝ)*‖f k‖) atTop (𝓝 0))
    (hg : ∃ B : ℝ, ∀ k : ℕ, ‖g k‖ ≤ (k:ℝ)*B) :
    Tendsto (fun k => f k * g k) atTop (𝓝 0) ∧
    Tendsto (fun k => g k * f k) atTop (𝓝 0) := by
  obtain ⟨B,hB⟩ := hg
  have h : Tendsto (fun k => ‖f k‖ * ‖g k‖) atTop (𝓝 0) := by
    have h' := hf.mul_const B
    rw [zero_mul] at h'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h' ?_ ?_
    · exact Eventually.of_forall fun i => by positivity
    · filter_upwards with k
      apply (mul_le_mul_of_nonneg_left (hB k) (norm_nonneg (f k))).trans
      exact le_of_eq (by ring)
  constructor
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun _ => norm_mul_le _ _)
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun k =>
        (norm_mul_le (g k) (f k)).trans_eq (mul_comm _ _))

theorem vanish (ht : 0 < t) (hu : Good (D t n) u 0) (C : Mat n) :
    Tendsto (fun k => (D t n * kernel t n ^ k) * places (kernel t n) C k)
      atTop (𝓝 0) ∧
    Tendsto (fun k => places (kernel t n) C k * (D t n * kernel t n ^ k))
      atTop (𝓝 0) :=
  products (damped ht hu) (places_bound (all_limit ht hu) C)

end
end Theory.KitaevCut.Accum
